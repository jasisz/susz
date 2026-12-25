// The walk back (owners, numbers, the frontier's items) and the writer of
// the canonical layout (spec section 9).
//
// Visiting an expression replaces its owner with its reverse position in
// MAIN or in its theorem's block. For MAIN we keep a base every 65536 ids,
// so the difference fits a u16. Proof positions use all 16 bits, with a
// full-width exception for long proofs. A child of a proof is in MAIN iff
// it is in the frontier. The workers need no numbers from earlier writes.

use super::pk::{
    rv, wv, LongLeaves, Pk, Wide, BOTH_EXPLICIT, FAR, FLAG, LONG, MAIN, NONE, PREV_LEFT, SEG,
};
use super::{cant, inv, Stats, R};
use crate::format;
use std::collections::HashMap;
use std::io::Write;

const UNUSED: u32 = u32::MAX;
const USED: u32 = u32::MAX - 1;
// the bit of a k column entry the walk back sets on a frontier item
const KFLAG: u8 = 0x20;
const GROUP: usize = 1 << 16;
const _: () = assert!(SEG as usize % GROUP == 0);

struct Sink<'w, W: Write> {
    w: &'w mut W,
    total: u64,
}

impl<W: Write> Sink<'_, W> {
    fn put(&mut self, b: &[u8]) -> R<()> {
        if b.is_empty() {
            return Ok(());
        }
        self.w
            .write_all(b)
            .map_err(|e| cant!("cannot write: {e}"))?;
        self.total += b.len() as u64;
        Ok(())
    }
}

#[inline(always)]
unsafe fn pv(mut p: *mut u8, mut v: u64) -> *mut u8 {
    while v >= 128 {
        *p = (v as u8) | 128;
        p = p.add(1);
        v >>= 7;
    }
    *p = v as u8;
    p.add(1)
}

// Every declared name once (spec 5.2), checked on canonical names: one bit
// per canonical name; the declaration that took a name first is looked for
// again only when a name comes twice.
fn unique_names(cn: &crate::canon::Canon, canon: &[u32], dmeta: &[u32], stream: &[u8]) -> R<()> {
    let mut seen: Vec<u64> = vec![0; cn.count().div_ceil(64)];
    let mut q = 0usize;
    let mut di = 0u32;
    while q < dmeta.len() {
        let cnt = dmeta[q + 1] as usize;
        for (j, &n) in dmeta[q + 2..q + 2 + cnt].iter().enumerate() {
            let c = canon[n as usize] as usize;
            if c == crate::canon::ANON as usize {
                // Lean accepts such an export; MAIN cannot hold it (spec 5.2, 9.2)
                return Err(cant!("declaration {di} declares the anonymous name"));
            }
            let (w, bit) = (c / 64, 1u64 << (c % 64));
            if seen[w] & bit != 0 {
                let first = first_declaring(canon, dmeta, c as u32, q + 2 + j);
                let name = cn.display(stream, c as u32);
                return Err(if first == di {
                    inv!("declaration {di} declares {name} twice")
                } else {
                    inv!("{name} is declared twice (declarations {first} and {di})")
                });
            }
            seen[w] |= bit;
        }
        q += 2 + cnt;
        di += 1;
    }
    Ok(())
}

// The declaration that declares canonical name c first, before dmeta[upto].
#[cold]
fn first_declaring(canon: &[u32], dmeta: &[u32], c: u32, upto: usize) -> u32 {
    let (mut q, mut di) = (0usize, 0u32);
    while q < upto {
        let cnt = dmeta[q + 1] as usize;
        let end = (q + 2 + cnt).min(upto);
        if dmeta[q + 2..end].iter().any(|&n| canon[n as usize] == c) {
            return di;
        }
        q += 2 + cnt;
        di += 1;
    }
    di
}

// A run of expressions one block owns: start..end, block o.
#[derive(Clone, Copy)]
struct Run {
    start: u32,
    end: u32,
    o: u32,
}

// Where a segment starts: in the stream at p (inside a run record with left
// expressions of it still to come, or at a record), at expression e0, with
// the ids and positions of the columns there.
#[derive(Clone, Copy, Default)]
struct Seg {
    p: usize,
    left: u32,
    e0: u32,
    e1: u32,
    name_id: usize,
    level_id: usize,
    di: u32,
    sn: usize,
    sl: usize, // byte offset in x
    m0: u32,
}

// A declaration record of a segment: its offset in the segment's MAIN bytes,
// its INDEX kind, and for one with a block, where the block length goes.
struct Dec {
    off: usize,
    kind: u8,
    hole: usize,
    di: u32,
}

// There are at most SEG pieces in a segment, but a single literal can
// put the next byte past 4 GiB. Use u32 for links and usize for offsets.
struct Piece {
    owner: u32,
    next: u32,
    start: usize,
}

// The next piece in the arena ends this one. The link to the next
// piece of the same block can skip any number of other blocks.
fn piece_range(pieces: &[Piece], i: usize, arena_len: usize) -> std::ops::Range<usize> {
    pieces[i].start..pieces.get(i + 1).map_or(arena_len, |p| p.start)
}

#[derive(Default)]
struct SegOut {
    main: Vec<u8>,
    decls: Vec<Dec>,
    // the records of the blocks' expressions in this segment, in arena order
    arena: Vec<u8>,
    pieces: Vec<Piece>,
    // first and last piece per block from the segment's first declaration on
    head: Vec<u32>,
    tail: Vec<u32>,
    // a block whose declaration came before the segment (never so)
    bad: bool,
    // where it ended, to check against where the next one starts
    end: (usize, u32, usize, usize, u32, usize, usize, u32),
}

impl SegOut {
    fn start_piece(&mut self, base: u32, owner: u32, start: usize) {
        let rel = (owner - base) as usize;
        if rel >= self.head.len() {
            self.head.resize(rel + 1, u32::MAX);
            self.tail.resize(rel + 1, u32::MAX);
        }
        let ix = self.pieces.len() as u32;
        self.pieces.push(Piece {
            owner,
            next: u32::MAX,
            start,
        });
        match self.tail[rel] {
            u32::MAX => self.head[rel] = ix,
            t => self.pieces[t as usize].next = ix,
        }
        self.tail[rel] = ix;
    }

    fn block_parts(&self, rel: usize) -> impl Iterator<Item = &[u8]> + Clone {
        let mut q = self.head.get(rel).copied().unwrap_or(u32::MAX);
        std::iter::from_fn(move || {
            if q == u32::MAX {
                return None;
            }
            let i = q as usize;
            q = self.pieces[i].next;
            Some(&self.arena[piece_range(&self.pieces, i, self.arena.len())])
        })
    }
}

#[cfg(target_pointer_width = "64")]
#[test]
fn piece_offsets_cross_four_gib() {
    // Exercise the metadata without allocating the literal.
    let mut so = SegOut::default();
    let edge = 1usize << 32;
    so.start_piece(7, 7, 0);
    so.start_piece(7, 8, edge - 1);
    so.start_piece(7, 7, edge + 1);
    let end = edge + 5;
    assert_eq!(piece_range(&so.pieces, 0, end), 0..edge - 1);
    assert_eq!(piece_range(&so.pieces, 1, end), edge - 1..edge + 1);
    assert_eq!(piece_range(&so.pieces, 2, end), edge + 1..end);
}

#[test]
fn interleaved_pieces_follow_their_owner() {
    let mut so = SegOut::default();
    for (owner, part) in [(9, "ab"), (7, "c"), (9, "d"), (7, "ef")] {
        so.start_piece(7, owner, so.arena.len());
        so.arena.extend_from_slice(part.as_bytes());
    }
    assert!(so.block_parts(0).eq([&b"c"[..], &b"ef"[..]]));
    assert!(so.block_parts(1).next().is_none());
    assert!(so.block_parts(2).eq([&b"ab"[..], &b"d"[..]]));
    assert!(so.block_parts(3).next().is_none());
}

// What the workers read: the columns, the owner slots as the walk back left
// them, the frontier items' bits, the stream.
struct Ctx<'a> {
    ow: *const u16,
    k: *const u8,
    a: *const u32,
    long_leaves: &'a LongLeaves,
    // per 32 expressions: frontier items before them (high half), and which
    // of them are frontier items (low half)
    fw: *const u64,
    x: &'a [u8],
    s: &'a [u8],
    runs: &'a [Run],
    size: &'a [u32],
    name_f: &'a [u32],
    level_f: &'a [u32],
    mm: u32,
    main_base: &'a [u32],
    wide: &'a Wide,
    segs: &'a [Seg],
    // the buffers of segments already joined, for the next ones
    pool: std::sync::Mutex<Vec<SegOut>>,
    // columns given back once a segment is written
    kcol: &'a [u8],
    acol: &'a [u32],
    extra: &'a [u32],
}
unsafe impl Sync for Ctx<'_> {}

impl Ctx<'_> {
    #[inline(always)]
    unsafe fn main_position(&self, i: u32) -> u32 {
        self.main_base[i as usize / GROUP] + *self.ow.add(i as usize) as u32
    }

    #[inline(always)]
    unsafe fn proof_position<const LARGE: bool>(&self, i: u32) -> u32 {
        let v = *self.ow.add(i as usize);
        if LARGE && v >= LONG {
            self.wide.get(i as usize, v - LONG)
        } else {
            v as u32
        }
    }
}

pub fn write<W: Write>(pk: Pk, w: &mut W, threads: usize) -> R<Stats> {
    let mut tm = super::Times::new();
    let mut pk = pk;
    let n = pk.exprs as usize;
    let nd = pk.decls as usize;
    if pk.names == u32::MAX || pk.levels == u32::MAX || pk.decls == u32::MAX {
        return Err(cant!("more than 2^32 - 1 names, levels or declarations"));
    }
    // The names' part (canonical names, each declared once, INDEX's name
    // table) needs nothing of the walk back: on several workers it runs
    // beside it, its error still coming before any other.
    let mut names_in = Some(NamesIn {
        cn: std::mem::take(&mut pk.cn),
        canon: std::mem::take(&mut pk.canon),
        dmeta: std::mem::take(&mut pk.dmeta),
        later: pk.canon_later,
        names: pk.names,
    });
    let beside = threads > 1;
    let mut table: Option<Vec<u8>> = None;
    if !beside {
        table = Some(names_part(names_in.take().unwrap(), &pk.stream)?);
        tm.lap("names");
    }
    let mut name_f: Vec<u32> = vec![UNUSED; pk.names as usize];
    let mut level_f: Vec<u32> = vec![UNUSED; pk.levels as usize];
    let mut cols = std::mem::take(&mut pk.cols);
    let mut chk: R<()> = Ok(());
    if cols.k.len() != n || cols.a.len() != n || pk.owner.len() != n {
        chk = Err(cant!("internal: expression counts disagree"));
    }
    // the segments: where the reading saw each SEG-th expression start
    let threads = threads.max(1);
    let s = &pk.stream[..];
    let mut segs = vec![Seg {
        name_id: 1,
        level_id: 1,
        ..Seg::default()
    }];
    for x in &pk.segs {
        segs.push(Seg {
            p: x.p,
            left: x.left,
            e0: x.e0,
            name_id: x.name_id as usize,
            level_id: x.level_id as usize,
            di: x.di,
            ..Seg::default()
        });
    }
    if chk.is_ok()
        && (segs.windows(2).any(|w| w[1].e0 <= w[0].e0) || segs.last().unwrap().e0 as usize > n)
    {
        chk = Err(cant!("internal: segments disagree"));
    }
    if chk.is_err() {
        if let Some(ni) = names_in.take() {
            names_part(ni, s)?;
        }
        chk?;
    }
    for j in 0..segs.len() {
        segs[j].e1 = if j + 1 < segs.len() {
            segs[j + 1].e0
        } else {
            n as u32
        };
    }
    // block sizes, by declaration
    let mut size: Vec<u32> = vec![0; nd];
    let mut runs: Vec<Run> = Vec::new();
    // frontier items: per 32 expressions, the items before them (high half)
    // and which of them are items (low half)
    let mut fw: Vec<u64> = vec![0; n.div_ceil(32)];
    // The walk back: an expression is owned by theorem T when only T's value
    // reaches it (through expressions T owns); every other one is in MAIN.
    // Children of owned expressions get FLAG: those in MAIN are frontier items.
    // It stops at each segment's start to note where the columns are there.
    let mut main_base = vec![0u32; n.div_ceil(GROUP)];
    let wide = &mut pk.wide;
    let bases: Vec<u32> = segs.iter().map(|s| s.di).collect();
    let (owp, kvp) = (pk.owner.as_mut_ptr(), cols.k.as_mut_ptr());
    let (names_res, walked) = std::thread::scope(|sc| {
        let h = names_in
            .take()
            .map(|ni| sc.spawn(move || names_part(ni, s)));
        let walked = (|| -> R<u32> {
            unsafe {
                let mut wk = Wk {
                    ow: owp,
                    wide,
                    bases: &bases,
                    base: 0,
                    kv: kvp,
                    av: cols.a.as_ptr(),
                    extra: &cols.extra,
                    fw: fw.as_mut_ptr(),
                    ni: cols.extra.len(),
                    li: cols.x.len(),
                    m: 0,
                };
                let mut e = n;
                for sg in segs.iter_mut().rev() {
                    // GROUP divides SEG. At most GROUP - 1 MAIN items
                    // can follow any one item within its own group.
                    while e > sg.e0 as usize {
                        let group = (e - 1) / GROUP;
                        let lo = group * GROUP;
                        wk.base = wk.m;
                        main_base[group] = wk.m;
                        while e > lo {
                            let code = *wk.ow.add(e - 1) & !FLAG;
                            e = if code == MAIN || code == NONE {
                                walk_main(&mut wk, e, lo, &cols.x, &cols.long_leaves)
                            } else {
                                let v = if code >= FAR {
                                    wk.wide.get(e - 1, code - FAR)
                                } else {
                                    sg.di + code as u32 - 1
                                };
                                let (start, count) = walk_owned(
                                    &mut wk,
                                    e,
                                    lo,
                                    v,
                                    size[v as usize],
                                    code,
                                    &cols.x,
                                    &cols.long_leaves,
                                    &mut name_f,
                                    &mut level_f,
                                );
                                size[v as usize] = count;
                                runs.push(Run {
                                    start: start as u32,
                                    end: e as u32,
                                    o: v,
                                });
                                start
                            };
                        }
                    }
                    sg.sn = wk.ni;
                    sg.sl = wk.li;
                    // MAIN expressions after the start, for now
                    sg.m0 = wk.m;
                }
                if wk.ni != 0 || wk.li != 0 {
                    return Err(cant!("internal: records disagree"));
                }
                Ok(wk.m)
            }
        })();
        (h.map(|h| h.join().unwrap()), walked)
    });
    if let Some(r) = names_res {
        table = Some(r?);
    }
    let table = table.unwrap_or_default();
    let mm: u32 = walked?;
    tm.lap("walk back");
    runs.reverse();
    let mut f0 = 0u64;
    for x in fw.iter_mut() {
        let c = (*x as u32).count_ones() as u64;
        *x |= f0 << 32;
        f0 += c;
    }
    for sg in segs.iter_mut() {
        sg.m0 = mm - sg.m0;
    }
    // the frontier's names and levels numbered in id order
    let mut f = 0u32;
    for x in name_f.iter_mut().filter(|x| **x == USED) {
        *x = f;
        f += 1;
    }
    f = 0;
    for x in level_f.iter_mut().filter(|x| **x == USED) {
        *x = f;
        f += 1;
    }
    tm.lap("renumber");

    let mut sink = Sink { w, total: 0 };
    let mut hd: Vec<u8> = format::MAGIC.to_vec();
    hd.extend_from_slice(&format::MAJOR.to_le_bytes());
    hd.extend_from_slice(&[0u8; 6]);
    sink.put(&hd)?;
    let moff = sink.total;
    if name_f[0] != UNUSED {
        sink.put(&[19, 0, 1])?;
    }
    if level_f[0] != UNUSED {
        sink.put(&[19, 1, 1])?;
    }

    // INDEX entries: kind, offset of the record's tag byte in MAIN, block length
    let mut ix_kind: Vec<u8> = Vec::new();
    let mut ix_off: Vec<u64> = Vec::new();
    let mut ix_blen: Vec<u64> = Vec::new();
    // a flagged inductive block (kind 7) was written: FLAGS goes in. A file
    // with FLAGS has no kind-5 block, so the export is flagged throughout or
    // not at all.
    let mut flagged = false;
    let mut plain = false;
    // a block without isReflexive (kind 8) was written: NOREFL goes in too.
    // A file with NOREFL has no kind-5 or kind-7 block.
    let mut unrefl = false;
    let mut refl = false;
    ix_kind.reserve(nd);
    ix_off.reserve(nd);
    // PROOFS grows while the columns already written are given back (its
    // pages are only taken as they are written).
    let mut proofs: Vec<u8> = Vec::with_capacity(n * 3 + n / 2 + 4096);
    let mut lazy = 0u64;
    // block parts of the segments joined so far whose declaration is still to come
    let mut carry: HashMap<u32, Vec<u8>> = HashMap::new();
    let mut prev_end = (0usize, 0u32, 1usize, 1usize, 0u32, 0usize, 0usize, 0u32);
    {
        let ctx = Ctx {
            ow: pk.owner.as_ptr(),
            k: cols.k.as_ptr(),
            a: cols.a.as_ptr(),
            long_leaves: &cols.long_leaves,
            fw: fw.as_ptr(),
            x: &cols.x,
            s,
            runs: &runs,
            size: &size,
            name_f: &name_f,
            level_f: &level_f,
            mm,
            main_base: &main_base,
            wide: &pk.wide,
            segs: &segs,
            kcol: &cols.k,
            acol: &cols.a,
            extra: &cols.extra,
            pool: std::sync::Mutex::new(Vec::new()),
        };
        let mut join = |j: usize, so: SegOut| -> R<()> {
            let sg = &segs[j];
            let start = (
                sg.p,
                sg.e0,
                sg.name_id,
                sg.level_id,
                sg.di,
                sg.sn,
                sg.sl,
                sg.m0,
            );
            if j > 0 && start != prev_end {
                return Err(cant!("internal: segments disagree"));
            }
            prev_end = so.end;
            if so.bad {
                return Err(cant!("internal: a block before its segment"));
            }
            let (main, arena, pieces) = (&so.main, &so.arena, &so.pieces);
            let base = sg.di;
            let mut pos = 0usize;
            for d in &so.decls {
                flagged |= d.kind == 7 || d.kind == 8;
                plain |= d.kind == 5;
                if flagged && plain {
                    return Err(inv!(
                        "inductive types with and without their flags in one export \
                         (declaration {}): every one carries them or none does",
                        d.di
                    ));
                }
                unrefl |= d.kind == 8;
                refl |= d.kind == 5 || d.kind == 7;
                if unrefl && refl {
                    return Err(inv!(
                        "inductive types with and without isReflexive in one export \
                         (declaration {}): every one carries it or none does",
                        d.di
                    ));
                }
                sink.put(&main[pos..d.off])?;
                pos = d.off;
                ix_off.push(sink.total - moff);
                ix_kind.push(d.kind);
                if d.hole != usize::MAX {
                    sink.put(&main[pos..d.hole])?;
                    pos = d.hole;
                    let before = carry.remove(&d.di).unwrap_or_default();
                    let rel = (d.di - base) as usize;
                    let parts = so.block_parts(rel);
                    let blen =
                        before.len() as u64 + parts.clone().map(|p| p.len() as u64).sum::<u64>();
                    let mut v = Vec::with_capacity(10);
                    wv(&mut v, blen);
                    sink.put(&v)?;
                    ix_blen.push(blen);
                    proofs.extend_from_slice(&before);
                    for bytes in parts {
                        proofs.extend_from_slice(bytes);
                    }
                    lazy += 1;
                }
            }
            sink.put(&main[pos..])?;
            // the blocks whose declarations come later
            for (i, piece) in pieces.iter().enumerate() {
                if piece.owner >= so.end.4 {
                    carry
                        .entry(piece.owner)
                        .or_default()
                        .extend_from_slice(&arena[piece_range(pieces, i, arena.len())]);
                }
            }
            ctx.pool.lock().unwrap().push(so);
            Ok(())
        };
        pipeline(
            threads,
            segs.len(),
            |j| unsafe { write_seg(&ctx, j) },
            &mut join,
        )?;
    }
    if prev_end.0 != s.len()
        || prev_end.1 as usize != n
        || prev_end.4 as usize != nd
        || prev_end.7 != mm
        || !carry.is_empty()
    {
        return Err(cant!("internal: counts disagree"));
    }
    tm.lap("MAIN+blocks");
    drop(fw);
    drop(runs);
    cols.give_back();
    super::give_back(std::mem::take(&mut pk.owner));
    drop(pk.wide);
    let mlen = sink.total - moff;
    let mut dir: Vec<(u16, u16, u64, u64)> = Vec::new();
    if flagged {
        // empty, so it starts where MAIN does: first in the directory
        dir.push((format::SEC_FLAGS, format::MUST_UNDERSTAND, moff, 0));
    }
    if unrefl {
        dir.push((format::SEC_NOREFL, format::MUST_UNDERSTAND, moff, 0));
    }
    if pk.byte_arrays {
        dir.push((format::SEC_BYTE_ARRAY, format::MUST_UNDERSTAND, moff, 0));
    }
    if pk.nondep {
        dir.push((format::SEC_NONDEP, format::MUST_UNDERSTAND, moff, 0));
    }
    dir.push((format::SEC_MAIN, format::MUST_UNDERSTAND, moff, mlen));
    let poff = sink.total;
    let plen = proofs.len() as u64;
    if lazy > 0 {
        sink.put(&proofs)?;
        dir.push((format::SEC_PROOFS, format::MUST_UNDERSTAND, poff, plen));
    }
    super::give_back(proofs);
    tm.lap("PROOFS out");
    let ix = build_index(&ix_kind, &ix_off, &ix_blen, &table);
    let off = sink.total;
    sink.put(&ix)?;
    let index_bytes = ix.len() as u64;
    dir.push((format::SEC_INDEX, 0, off, index_bytes));
    tm.lap("INDEX");
    let soff = sink.total;
    sink.put(&pk.meta)?;
    dir.push((format::SEC_SOURCE, 0, soff, pk.meta.len() as u64));
    let mut t: Vec<u8> = Vec::new();
    for x in [pk.names, pk.levels, mm, pk.decls] {
        t.extend_from_slice(&x.to_le_bytes());
    }
    t.extend_from_slice(&(dir.len() as u32).to_le_bytes());
    for &(id, fl, off, len) in &dir {
        t.extend_from_slice(&id.to_le_bytes());
        t.extend_from_slice(&fl.to_le_bytes());
        t.extend_from_slice(&0u32.to_le_bytes());
        t.extend_from_slice(&off.to_le_bytes());
        t.extend_from_slice(&len.to_le_bytes());
    }
    let tlen = 16 + 4 + 24 * dir.len() as u32 + 8;
    t.extend_from_slice(&tlen.to_le_bytes());
    t.extend_from_slice(&format::END_MAGIC);
    sink.put(&t)?;
    Ok(Stats {
        names: pk.names as u64,
        levels: pk.levels as u64,
        exprs: n as u64,
        main_exprs: mm as u64,
        decls: nd as u64,
        blocks: lazy,
        main_bytes: mlen,
        proofs_bytes: if lazy > 0 { plen } else { 0 },
        index_bytes,
        source_bytes: pk.meta.len() as u64,
        file_bytes: sink.total,
        parallel: false,
    })
}

// make(0..count) on up to `threads` workers, each result handed to join in
// order on this thread; the workers stay at most a few segments ahead.
fn pipeline<T: Send>(
    threads: usize,
    count: usize,
    make: impl Fn(usize) -> T + Sync,
    join: &mut impl FnMut(usize, T) -> R<()>,
) -> R<()> {
    if threads <= 1 || count <= 1 {
        for j in 0..count {
            join(j, make(j))?;
        }
        return Ok(());
    }
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::{mpsc, Condvar, Mutex};
    let next = AtomicUsize::new(0);
    let stop = AtomicBool::new(false);
    // segments joined so far
    let done = Mutex::new(0usize);
    let cv = Condvar::new();
    let ahead = threads;
    let (tx, rx) = mpsc::channel::<(usize, T)>();
    std::thread::scope(|sc| {
        for _ in 0..threads.min(count) {
            let tx = tx.clone();
            let (next, stop, done, cv, make) = (&next, &stop, &done, &cv, &make);
            sc.spawn(move || loop {
                let j = next.fetch_add(1, Ordering::Relaxed);
                if j >= count {
                    break;
                }
                {
                    let mut d = done.lock().unwrap();
                    while j >= *d + ahead && !stop.load(Ordering::Relaxed) {
                        d = cv.wait(d).unwrap();
                    }
                }
                if stop.load(Ordering::Relaxed) {
                    break;
                }
                if tx.send((j, make(j))).is_err() {
                    break;
                }
            });
        }
        drop(tx);
        let mut wait: Vec<Option<T>> = (0..count).map(|_| None).collect();
        let mut j = 0usize;
        let res = (|| {
            while j < count {
                let Ok((i, r)) = rx.recv() else {
                    return Err(cant!("internal: a worker stopped"));
                };
                wait[i] = Some(r);
                while j < count {
                    let Some(r) = wait[j].take() else { break };
                    join(j, r)?;
                    j += 1;
                    *done.lock().unwrap() = j;
                    cv.notify_all();
                }
            }
            Ok(())
        })();
        if res.is_err() {
            stop.store(true, Ordering::Relaxed);
            cv.notify_all();
            drop(rx);
        }
        res
    })
}

// The segment j's MAIN bytes and block parts.
unsafe fn write_seg(cx: &Ctx, j: usize) -> SegOut {
    let sg = &cx.segs[j];
    let s = cx.s;
    let mut so = cx.pool.lock().unwrap().pop().unwrap_or_default();
    so.main.clear();
    so.decls.clear();
    so.arena.clear();
    so.pieces.clear();
    so.head.clear();
    so.tail.clear();
    let mut st = St {
        e: sg.e0,
        sn: sg.sn,
        sl: sg.sl,
        mains: 0,
        r: cx.runs.partition_point(|r| r.end <= sg.e0),
        last: u32::MAX,
        base: sg.di,
    };
    let e1 = sg.e1;
    let mut p = sg.p;
    let (mut name_id, mut level_id, mut di) = (sg.name_id, sg.level_id, sg.di);
    let mut whole = true;
    if sg.left > 0 {
        let take = sg.left.min(e1 - st.e);
        let to = st.e + take;
        exprs(cx, &mut st, to, &mut so);
        whole = take == sg.left;
    }
    while whole && p < s.len() {
        let tag = s[p];
        match tag {
            1 | 2 => {
                let q0 = p;
                p += 1;
                rv(s, &mut p);
                let x = rv(s, &mut p);
                if tag == 1 {
                    p += x as usize;
                }
                so.main.extend_from_slice(&s[q0..p]);
                if cx.name_f[name_id] != UNUSED {
                    so.main.extend_from_slice(&[19, 0, 1]);
                }
                name_id += 1;
            }
            3..=6 => {
                let q0 = p;
                p += 1;
                rv(s, &mut p);
                if tag == 4 || tag == 5 {
                    rv(s, &mut p);
                }
                so.main.extend_from_slice(&s[q0..p]);
                if cx.level_f[level_id] != UNUSED {
                    so.main.extend_from_slice(&[19, 1, 1]);
                }
                level_id += 1;
            }
            20 => {
                if st.e == e1 {
                    break;
                }
                p += 1;
                let k = rv(s, &mut p) as u32;
                let take = k.min(e1 - st.e);
                let to = st.e + take;
                exprs(cx, &mut st, to, &mut so);
                if take < k {
                    break;
                }
            }
            _ => {
                // 18: a declaration
                p += 1;
                let kind = s[p];
                p += 1;
                let blocked = cx.size[di as usize] > 0;
                let off = so.main.len();
                let out = &mut so.main;
                out.push(18);
                // MAIN expressions before this record
                let mnext = (sg.m0 + st.mains) as u64;
                let mm = cx.mm as u64;
                let back = |c: u32| -> u64 { mnext + cx.main_position(c) as u64 + 1 - mm };
                let mut hole = usize::MAX;
                out.push(if blocked { 6 } else { kind });
                loop {
                    let t = s[p];
                    p += 1;
                    match t {
                        0 => {
                            let l = rv(s, &mut p) as usize;
                            out.extend_from_slice(&s[p..p + l]);
                            p += l;
                        }
                        1 | 2 if !blocked || t == 1 => {
                            let c = rv(s, &mut p) as u32;
                            wv(out, back(c));
                        }
                        2 => {
                            // the value: block length (joined later) and expression count
                            rv(s, &mut p);
                            hole = out.len();
                            wv(out, cx.size[di as usize] as u64);
                        }
                        _ => break,
                    }
                }
                so.decls.push(Dec {
                    off,
                    kind: if blocked { 6 } else { kind },
                    hole,
                    di,
                });
                di += 1;
            }
        }
    }
    so.end = (
        p,
        st.e,
        name_id,
        level_id,
        di,
        st.sn,
        st.sl,
        sg.m0 + st.mains,
    );
    // the columns of this segment are not read again
    let (e0, e1) = (sg.e0 as usize, sg.e1 as usize);
    super::give_back_range(cx.kcol, e0, e1);
    super::give_back_range(cx.acol, e0, e1);
    super::give_back_range(cx.extra, sg.sn, st.sn);
    so
}

// Where a worker is in its segment.
struct St {
    e: u32,
    sn: usize,
    sl: usize, // byte offset in x
    mains: u32,
    // the next owned run, the block written last, the segment's first declaration
    r: usize,
    last: u32,
    base: u32,
}

// The expressions from st.e to end: MAIN ones into so.main, owned ones into
// their block's part.
#[inline(never)]
unsafe fn exprs(cx: &Ctx, st: &mut St, end: u32, so: &mut SegOut) {
    let runs = cx.runs;
    while st.e < end {
        while st.r < runs.len() && runs[st.r].end <= st.e {
            st.r += 1;
        }
        if st.r < runs.len() && runs[st.r].start <= st.e {
            let o = runs[st.r].o;
            let stop = runs[st.r].end.min(end);
            if st.last != o {
                if o < st.base {
                    so.bad = true;
                    st.e = stop;
                    continue;
                }
                so.start_piece(st.base, o, so.arena.len());
                st.last = o;
            }
            if cx.size[o as usize] > LONG as u32 {
                owned_run::<true>(cx, st, stop, cx.size[o as usize], &mut so.arena);
            } else {
                owned_run::<false>(cx, st, stop, cx.size[o as usize], &mut so.arena);
            }
        } else {
            let stop = if st.r < runs.len() {
                runs[st.r].start.min(end)
            } else {
                end
            };
            while st.e < stop {
                let cend = stop.min(st.e.saturating_add(32768));
                so.main.reserve(32768 * 24);
                main_run(cx, st, cend, &mut so.main);
            }
        }
    }
}

// The walk back's columns and where it is in them.
struct Wk<'a> {
    ow: *mut u16,
    wide: &'a mut Wide,
    bases: &'a [u32],
    base: u32,
    kv: *mut u8,
    av: *const u32,
    extra: &'a [u32],
    fw: *mut u64,
    // the extra words and leaf bytes before the expression reached
    ni: usize,
    li: usize,
    // expressions in MAIN
    m: u32,
}

// How many expressions ahead the walk back asks for its children's slots.
const PD: usize = 32;

// A hint that *p is about to be read and written; never faults.
#[inline(always)]
unsafe fn prefetch(p: *const u16) {
    #[cfg(target_arch = "aarch64")]
    std::arch::asm!("prfm pstl1keep, [{0}]", in(reg) p, options(nostack, preserves_flags, readonly));
    #[cfg(target_arch = "x86_64")]
    std::arch::x86_64::_mm_prefetch(p as *const i8, std::arch::x86_64::_MM_HINT_T0);
    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    let _ = p;
}

// The explicit child is the one likely to be far away. The predecessor
// shares a cache line with the current expression most of the time.
// At a leaf the word is a length, not an id. This non-faulting hint uses
// wrapping arithmetic and never dereferences the resulting pointer.
#[inline(always)]
unsafe fn prefetch_child(ow: *const u16, av: *const u32, i: usize) {
    if i >= PD {
        prefetch(ow.wrapping_add(*av.add(i - PD) as usize));
    }
}

// Read the extra words in reverse order: a second child, then a binder name.
#[inline(always)]
fn walk_child(extra: &[u32], ni: &mut usize, i: usize, k: u8) -> u32 {
    if k & BOTH_EXPLICIT != 0 {
        *ni -= 1;
        extra[*ni]
    } else {
        i as u32 - 1
    }
}

// The writer has already consumed the binder name, if any. Restore the
// order of children here only; the walk back marks both alike.
#[inline(always)]
fn read_pair(child: u32, extra: &[u32], sn: &mut usize, i: usize, k: u8) -> (u32, u32) {
    let other = if k & BOTH_EXPLICIT != 0 {
        let v = extra[*sn];
        *sn += 1;
        v
    } else {
        i as u32 - 1
    };
    if k & PREV_LEFT != 0 {
        (other, child)
    } else {
        (child, other)
    }
}

#[test]
fn predecessor_on_either_side_and_full_width_ids() {
    let e = u32::MAX - 1;
    for (a, b) in [(e - 1, 0), (1, e - 1), (e - 1, e - 1), (e - 2, e - 3)] {
        let (tag, child) = super::pk::pack_pair(e, 9, a, b);
        assert_eq!(tag & 15, 9);
        let words = [b];
        let extra = &words[..usize::from(a != e - 1 && b != e - 1)];
        let mut pos = extra.len();
        let other = walk_child(extra, &mut pos, e as usize, tag);
        assert_eq!(pos, 0);
        assert!((child, other) == (a, b) || (child, other) == (b, a));
        assert_eq!(
            read_pair(child, extra, &mut pos, e as usize, tag | KFLAG),
            (a, b)
        );
        assert_eq!(pos, extra.len());
    }
}

// Back from expression e - 1 while the expressions are in MAIN (owned by no
// declaration, or by several): their children are in MAIN too. Each one's
// slot takes the MAIN expressions after it. Returns how many expressions are
// left.
#[inline(never)]
unsafe fn walk_main(
    wk: &mut Wk,
    mut e: usize,
    lo: usize,
    xs: &[u8],
    long_leaves: &LongLeaves,
) -> usize {
    let (ow, kv, av, extra, fw) = (wk.ow, wk.kv, wk.av, wk.extra, wk.fw);
    let (mut ni, mut li, mut m) = (wk.ni, wk.li, wk.m);
    while e > lo {
        let i = e - 1;
        prefetch_child(ow, av, i);
        let x = *ow.add(i);
        if x & !FLAG != MAIN && x & !FLAG != NONE {
            break;
        }
        *ow.add(i) = (m - wk.base) as u16;
        m += 1;
        let kind = *kv.add(i);
        if x & FLAG != 0 {
            *kv.add(i) = kind | KFLAG;
            *fw.add(i / 32) |= 1 << (i % 32);
        }
        if kind != 0 {
            let other = walk_child(extra, &mut ni, i, kind);
            if kind & 15 >= 2 {
                ni -= 1;
            }
            let p1 = ow.add(*av.add(i) as usize);
            *p1 &= FLAG;
            let p2 = ow.add(other as usize);
            *p2 &= FLAG;
        } else {
            li -= long_leaves.len_at(i, *av.add(i));
            xchildren(
                xs,
                li,
                |c| {
                    let p = ow.add(c as usize);
                    *p &= FLAG;
                },
                |_| {},
                |_| {},
            );
        }
        e = i;
    }
    wk.ni = ni;
    wk.li = li;
    wk.m = m;
    e
}

// Back from expression e - 1 while declaration o owns the expressions: each
// child is owned by o too unless something else reaches it, and gets FLAG.
// Each one's slot takes the expressions of o after it, counting from c.
// Returns how many expressions are left and the new count.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
unsafe fn walk_owned(
    wk: &mut Wk,
    mut e: usize,
    lo: usize,
    o: u32,
    mut c: u32,
    code: u16,
    xs: &[u8],
    long_leaves: &LongLeaves,
    name_f: &mut [u32],
    level_f: &mut [u32],
) -> (usize, u32) {
    let (ow, kv, av, extra) = (wk.ow, wk.kv, wk.av, wk.extra);
    let (mut ni, mut li) = (wk.ni, wk.li);
    let wide = &mut *wk.wide;
    let mark = |wide: &mut Wide, c: u32| {
        let p = &mut *ow.add(c as usize);
        let base = wk.bases[c as usize / SEG as usize];
        *p = wide.mark(*p, c as usize, o, base) | FLAG;
    };
    while e > lo {
        let i = e - 1;
        prefetch_child(ow, av, i);
        let next = *ow.add(i) & !FLAG;
        // Different exception indices can denote the same theorem.
        // Conversely, the same index on two pages may name different ones.
        let same = if code < FAR {
            next == code
        } else {
            (FAR..NONE).contains(&next) && wide.get(i, next - FAR) == o
        };
        if !same {
            break;
        }
        if c >= LONG as u32 {
            *ow.add(i) = LONG + wide.put(i, c);
        } else {
            *ow.add(i) = c as u16;
        }
        c += 1;
        let kind = *kv.add(i);
        if kind != 0 {
            mark(wide, *av.add(i));
            mark(wide, walk_child(extra, &mut ni, i, kind));
            if kind & 15 >= 2 {
                ni -= 1;
                name_f[extra[ni] as usize] = USED;
            }
        } else {
            li -= long_leaves.len_at(i, *av.add(i));
            xchildren(
                xs,
                li,
                |c| mark(wide, c),
                |x| name_f[x as usize] = USED,
                |l| level_f[l as usize] = USED,
            );
        }
        e = i;
    }
    wk.ni = ni;
    wk.li = li;
    (e, c)
}

// The MAIN expressions from st.e to cend: their records into out (room for
// 24 bytes each reserved).
#[inline(never)]
unsafe fn main_run(cx: &Ctx, st: &mut St, cend: u32, out: &mut Vec<u8>) {
    let (sk, sa, extra) = (cx.k, cx.a, cx.extra);
    let (mut e, mut sn, mut sl) = (st.e, st.sn, st.sl);
    let mut ob = out.as_mut_ptr();
    let mut op = ob.add(out.len());
    while e < cend {
        let i = e as usize;
        let kx = *sk.add(i);
        let kind = (kx & 15) as u32;
        let oe = cx.main_position(e);
        let mref = |c: u32| (cx.main_position(c) - oe) as u64;
        match kind {
            1 => {
                *op = 10;
                let (a, b) = read_pair(*sa.add(i), extra, &mut sn, i, kx);
                op = pv(op.add(1), mref(a));
                op = pv(op, mref(b));
            }
            2..=9 => {
                *op = if kind < 6 { 11 } else { 12 };
                *op.add(1) = ((kind - 2) & 3) as u8;
                op = pv(op.add(2), extra[sn] as u64);
                sn += 1;
                let (a, b) = read_pair(*sa.add(i), extra, &mut sn, i, kx);
                op = pv(op, mref(a));
                op = pv(op, mref(b));
            }
            _ => {
                let lo = sl;
                sl += cx.long_leaves.len_at(i, *sa.add(i));
                out.set_len(op.offset_from(ob) as usize);
                main_other(cx.x, lo, out, mref);
                out.reserve(32768 * 24);
                ob = out.as_mut_ptr();
                op = ob.add(out.len());
            }
        }
        if kx & KFLAG != 0 {
            *op = 19;
            *op.add(1) = 2;
            *op.add(2) = 1;
            op = op.add(3);
        }
        e += 1;
    }
    out.set_len(op.offset_from(ob) as usize);
    st.mains += e - st.e;
    st.e = e;
    st.sn = sn;
    st.sl = sl;
}

// The expressions from st.e to stop, all of the block of size `size`: their
// records into its part.
#[inline(never)]
unsafe fn owned_run<const LARGE: bool>(
    cx: &Ctx,
    st: &mut St,
    stop: u32,
    size: u32,
    buf: &mut Vec<u8>,
) {
    let (sk, sa, extra) = (cx.k, cx.a, cx.extra);
    let (mut e, mut sn, mut sl) = (st.e, st.sn, st.sl);
    buf.reserve(64);
    let mut cb = buf.as_mut_ptr();
    let mut cp = cb.add(buf.len());
    let mut ce = cb.add(buf.capacity());
    while e < stop {
        let i = e as usize;
        if (ce.offset_from(cp) as usize) < 64 {
            buf.set_len(cp.offset_from(cb) as usize);
            let l = buf.len();
            buf.reserve(l.max(256));
            cb = buf.as_mut_ptr();
            cp = cb.add(buf.len());
            ce = cb.add(buf.capacity());
        }
        let kx = *sk.add(i);
        let kind = (kx & 15) as u32;
        let oe = cx.proof_position::<LARGE>(e);
        let er = |c: u32| -> u64 { owned_ref::<LARGE>(cx, oe, size, c) };
        match kind {
            1 => {
                *cp = 10;
                let (a, b) = read_pair(*sa.add(i), extra, &mut sn, i, kx);
                cp = pv(cp.add(1), er(a));
                cp = pv(cp, er(b));
            }
            2..=9 => {
                *cp = if kind < 6 { 11 } else { 12 };
                *cp.add(1) = ((kind - 2) & 3) as u8;
                cp = pv(cp.add(2), cx.name_f[extra[sn] as usize] as u64);
                sn += 1;
                let (a, b) = read_pair(*sa.add(i), extra, &mut sn, i, kx);
                cp = pv(cp, er(a));
                cp = pv(cp, er(b));
            }
            _ => {
                let lo = sl;
                sl += cx.long_leaves.len_at(i, *sa.add(i));
                buf.set_len(cp.offset_from(cb) as usize);
                owned_other(cx.x, lo, buf, &er, cx.name_f, cx.level_f);
                buf.reserve(64);
                cb = buf.as_mut_ptr();
                cp = cb.add(buf.len());
                ce = cb.add(buf.capacity());
            }
        }
        e += 1;
    }
    buf.set_len(cp.offset_from(cb) as usize);
    st.e = e;
    st.sn = sn;
    st.sl = sl;
}

// The reference from an expression of a block of `size` expressions, whose
// slot is oe, to c: back to an expression of the block, or to a frontier
// item (spec 9).
#[inline(always)]
unsafe fn owned_ref<const LARGE: bool>(cx: &Ctx, oe: u32, size: u32, c: u32) -> u64 {
    let w = *cx.fw.add(c as usize / 32);
    let b = c % 32;
    if (w >> b) & 1 != 0 {
        let before = (w >> 32) + ((w as u32) & ((1u32 << b) - 1)).count_ones() as u64;
        (size - oe) as u64 + before
    } else {
        (cx.proof_position::<LARGE>(c) - oe) as u64
    }
}

// The INDEX section (spec 6a.1): the declarations, then the name table.
fn build_index(kinds: &[u8], offs: &[u64], blens: &[u64], table: &[u8]) -> Vec<u8> {
    let nd = kinds.len();
    let mut ix: Vec<u8> = Vec::with_capacity(nd * 4 + table.len() + 1024);
    format::put_varint(&mut ix, nd as u64);
    let mut prev = 0u64;
    let mut b = 0usize;
    for i in 0..nd {
        ix.push(kinds[i]);
        format::put_varint(&mut ix, offs[i] - prev);
        prev = offs[i];
        if kinds[i] == 6 {
            format::put_varint(&mut ix, blens[b]);
            b += 1;
        }
    }
    ix.extend_from_slice(table);
    ix
}

// What the names' part takes.
struct NamesIn {
    cn: crate::canon::Canon,
    canon: Vec<u32>,
    dmeta: Vec<u32>,
    later: bool,
    names: u32,
}

// The canonical names made (when the reading left them), every declared
// name checked to be declared once, and INDEX's name table; the names given
// back after.
fn names_part(ni: NamesIn, stream: &[u8]) -> R<Vec<u8>> {
    let NamesIn {
        mut cn,
        mut canon,
        mut dmeta,
        later,
        names,
    } = ni;
    if later {
        (cn, canon) = super::par::make_canon(stream, names);
    }
    let r = unique_names(&cn, &canon, &dmeta, stream);
    let table = r.map(|()| name_table(&cn, &canon, &dmeta, stream));
    give_back_names(&mut cn, &mut canon, &mut dmeta);
    table
}

// The canonical names and the declarations' names, not needed any more.
fn give_back_names(cn: &mut crate::canon::Canon, canon: &mut Vec<u32>, dmeta: &mut Vec<u32>) {
    std::mem::take(cn).give_back();
    super::give_back(std::mem::take(canon));
    super::give_back(std::mem::take(dmeta));
}

// INDEX's name table: every declared name, sorted by key, front-coded.
// A key is its name's components root first, each `01 len bytes` or
// `02 value`; no component's bytes begin another's, so the keys in order
// are the names' tree walked parent first, each one's children in the order
// of their last components' bytes. The tree is the declared names and the
// prefixes they have.
fn name_table(cn: &crate::canon::Canon, canon: &[u32], dmeta: &[u32], stream: &[u8]) -> Vec<u8> {
    const NO: u32 = u32::MAX;
    // (prefix, name, its declaration or NO): the declared names first
    let mut tree: Vec<(u32, u32, u32)> = Vec::new();
    let mut seen: Vec<u64> = vec![0; cn.count().div_ceil(64)];
    let mut q = 0usize;
    let mut di = 0u32;
    while q < dmeta.len() {
        let cnt = dmeta[q + 1] as usize;
        for &nm in &dmeta[q + 2..q + 2 + cnt] {
            let c = canon[nm as usize];
            seen[c as usize / 64] |= 1 << (c % 64);
            tree.push((cn.pre[c as usize], c, di));
        }
        q += 2 + cnt;
        di += 1;
    }
    let keys = tree.len();
    for i in 0..keys {
        let mut x = tree[i].0;
        while x != crate::canon::ANON && seen[x as usize / 64] & 1 << (x % 64) == 0 {
            seen[x as usize / 64] |= 1 << (x % 64);
            let p = cn.pre[x as usize];
            tree.push((p, x, NO));
            x = p;
        }
    }
    drop(seen);
    // each one's last component's bytes, its first 8 big-endian beside
    // (zeros after fewer: they order the components or tie)
    let mut parts: Vec<u8> = Vec::new();
    let mut nodes: Vec<Node> = Vec::with_capacity(tree.len());
    for &(pre, x, d) in &tree {
        let at = parts.len();
        cn.key_part(stream, x, &mut parts);
        let p = &parts[at..];
        let mut h = [0u8; 8];
        let k = p.len().min(8);
        h[..k].copy_from_slice(&p[..k]);
        nodes.push(Node {
            head: u64::from_be_bytes(h),
            pre,
            x,
            at,
            d,
        });
    }
    drop(tree);
    // siblings together, in the order of their last components
    let part = |n: &Node| key_part_at(&parts, n.at);
    nodes.sort_unstable_by(|a, b| {
        (a.pre, a.head)
            .cmp(&(b.pre, b.head))
            .then_with(|| part(a).cmp(part(b)))
    });
    // each one's children: where they start and end in the order
    let mut pos: Vec<u32> = vec![NO; cn.count()];
    for (i, n) in nodes.iter().enumerate() {
        pos[n.x as usize] = i as u32;
    }
    let mut kids: Vec<(u32, u32)> = vec![(0, 0); nodes.len()];
    let mut roots = (0u32, 0u32);
    let mut i = 0usize;
    while i < nodes.len() {
        let p = nodes[i].pre;
        let mut j = i + 1;
        while j < nodes.len() && nodes[j].pre == p {
            j += 1;
        }
        if p == crate::canon::ANON {
            roots = (i as u32, j as u32);
        } else {
            kids[pos[p as usize] as usize] = (i as u32, j as u32);
        }
        i = j;
    }
    drop(pos);
    let mut ix: Vec<u8> = Vec::new();
    format::put_varint(&mut ix, keys as u64);
    // the key being walked, the last one written, how far they agree
    let mut cur: Vec<u8> = Vec::new();
    let mut last: Vec<u8> = Vec::new();
    let mut same = 0usize;
    // per level: the next sibling, the end of the siblings, the key's length above
    let mut stack: Vec<(u32, u32, usize)> = vec![(roots.0, roots.1, 0)];
    while let Some(top) = stack.last_mut() {
        if top.0 == top.1 {
            stack.pop();
            continue;
        }
        let (i, base) = (top.0 as usize, top.2);
        top.0 += 1;
        let n = &nodes[i];
        cur.truncate(base);
        cur.extend_from_slice(part(n));
        if same >= base {
            same = base;
            while same < cur.len() && same < last.len() && cur[same] == last[same] {
                same += 1;
            }
        }
        if n.d != NO {
            format::put_varint(&mut ix, same as u64);
            format::put_varint(&mut ix, (cur.len() - same) as u64);
            ix.extend_from_slice(&cur[same..]);
            format::put_varint(&mut ix, n.d as u64);
            last.truncate(same);
            last.extend_from_slice(&cur[same..]);
            same = cur.len();
        }
        let (lo, hi) = kids[i];
        if lo < hi {
            stack.push((lo, hi, cur.len()));
        }
    }
    ix
}

// A name of INDEX's name table's tree: the first 8 bytes of its last
// component, its prefix, itself, where its last component is, the
// declaration declaring it (or none).
struct Node {
    head: u64,
    at: usize,
    pre: u32,
    x: u32,
    d: u32,
}

// The key component (`01 len bytes` or `02 value`) at p[at..].
fn key_part_at(p: &[u8], at: usize) -> &[u8] {
    let (mut i, mut v, mut sh) = (at + 1, 0u64, 0);
    loop {
        let b = p[i];
        i += 1;
        v |= ((b & 127) as u64) << sh;
        if b < 128 {
            break;
        }
        sh += 7;
    }
    if p[at] == 1 {
        i += v as usize;
    }
    &p[at..i]
}

// The parts of an expression record of xbuf at off: expression children,
// its name, its levels.
#[inline(always)]
fn xchildren(
    xb: &[u8],
    off: usize,
    mut ch: impl FnMut(u32),
    mut name: impl FnMut(u32),
    mut level: impl FnMut(u32),
) {
    let mut q = off + 1;
    match xb[off] {
        8 => level(rv(xb, &mut q) as u32),
        9 => {
            name(rv(xb, &mut q) as u32);
            let k = rv(xb, &mut q);
            for _ in 0..k {
                level(rv(xb, &mut q) as u32);
            }
        }
        format::T_LET | format::T_LET_NONDEP => {
            name(rv(xb, &mut q) as u32);
            for _ in 0..3 {
                ch(rv(xb, &mut q) as u32);
            }
        }
        16 => {
            name(rv(xb, &mut q) as u32);
            rv(xb, &mut q);
            ch(rv(xb, &mut q) as u32);
        }
        _ => {}
    }
}

// Where the record of section 9 at off ends.
fn rec_end(xb: &[u8], off: usize) -> usize {
    let mut q = off + 1;
    match xb[off] {
        7 | 8 => {
            rv(xb, &mut q);
        }
        9 => {
            rv(xb, &mut q);
            let k = rv(xb, &mut q);
            for _ in 0..k {
                rv(xb, &mut q);
            }
        }
        format::T_LET | format::T_LET_NONDEP => {
            for _ in 0..4 {
                rv(xb, &mut q);
            }
        }
        14 | 15 | format::T_BYTE_ARRAY => {
            let l = rv(xb, &mut q) as usize;
            q += l;
        }
        16 => {
            for _ in 0..3 {
                rv(xb, &mut q);
            }
        }
        _ => unreachable!(),
    }
    q
}

#[inline(never)]
fn main_other(xb: &[u8], off: usize, out: &mut Vec<u8>, mref: impl Fn(u32) -> u64) {
    let tag = xb[off];
    let mut q = off + 1;
    match tag {
        format::T_LET | format::T_LET_NONDEP => {
            out.push(tag);
            wv(out, rv(xb, &mut q));
            for _ in 0..3 {
                let c = rv(xb, &mut q) as u32;
                wv(out, mref(c));
            }
        }
        16 => {
            out.push(16);
            wv(out, rv(xb, &mut q));
            wv(out, rv(xb, &mut q));
            let c = rv(xb, &mut q) as u32;
            wv(out, mref(c));
        }
        _ => {
            let end = rec_end(xb, off);
            out.extend_from_slice(&xb[off..end]);
        }
    }
}

#[inline(never)]
fn owned_other(
    xb: &[u8],
    off: usize,
    buf: &mut Vec<u8>,
    er: &dyn Fn(u32) -> u64,
    name_f: &[u32],
    level_f: &[u32],
) {
    let tag = xb[off];
    let mut q = off + 1;
    buf.push(tag);
    match tag {
        7 => {
            wv(buf, rv(xb, &mut q));
        }
        8 => {
            let l = rv(xb, &mut q) as usize;
            wv(buf, level_f[l] as u64);
        }
        9 => {
            let n = rv(xb, &mut q) as usize;
            wv(buf, name_f[n] as u64);
            let k = rv(xb, &mut q);
            wv(buf, k);
            for _ in 0..k {
                let l = rv(xb, &mut q) as usize;
                wv(buf, level_f[l] as u64);
            }
        }
        format::T_LET | format::T_LET_NONDEP => {
            let n = rv(xb, &mut q) as usize;
            wv(buf, name_f[n] as u64);
            for _ in 0..3 {
                let c = rv(xb, &mut q) as u32;
                wv(buf, er(c));
            }
        }
        14 | 15 | format::T_BYTE_ARRAY => {
            buf.pop();
            let end = rec_end(xb, off);
            buf.extend_from_slice(&xb[off..end]);
        }
        16 => {
            let n = rv(xb, &mut q) as usize;
            wv(buf, name_f[n] as u64);
            wv(buf, rv(xb, &mut q));
            let c = rv(xb, &mut q) as u32;
            wv(buf, er(c));
        }
        _ => unreachable!(),
    }
}
