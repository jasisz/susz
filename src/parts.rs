//! The parts of each constant of a Susz file (Kompot section 5), by hash,
//! for comparing two files constant by constant:
//!
//! - `sig`: the node hash of the declaration's exact encoding (spec 9.3)
//!   with the value and hints fields left out; for a member of an inductive
//!   block, of the whole block's encoding (recursor order included);
//! - `value`: the node hash of a definition's, theorem's or opaque's value
//!   (spec 9.3); empty for the others;
//! - `hints`: a definition's hints, as spec 9.3 encodes them; empty for the
//!   others.
//!
//! The hashes are the exact digest's node hashes but for Nat literals,
//! hashed by their little-endian digits (the same equality without
//! converting CFSG's huge literals to decimal), and for binder names, left
//! out except in inductive blocks ([`Enc::for_parts`]).
//!
//! MAIN is read in one thread (its records are checked in order); its
//! expressions are hashed after, in parallel by depth (each expression's
//! hash needs the ones it refers to), then the declarations and the proof
//! blocks, in parallel too. No hash depends on the number of threads.

use crate::digest::{self, list, susz_decl, susz_expr, susz_head, DeclV, Enc, Hints, Node, Nodes};
use crate::format;
use crate::read::{self, Block, Component, Event, Expr, File, Ref};
use std::cell::UnsafeCell;
use std::sync::atomic::{AtomicUsize, Ordering};

/// One constant's parts. A zero `value` or `hints` is empty.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct ConstParts {
    /// The exact digest's hash of its name: equal names, equal hashes.
    pub name: Node,
    pub sig: Node,
    pub value: Node,
    /// Spec 9.3's hints encoding, stored as it is: byte 0 is the tag plus
    /// one (1 opaque, 2 abbrev, 3 regular), bytes 1-8 the height.
    pub hints: Node,
}

/// Which rules a Susz file is checked by, apart from its declarations
/// (Kompot section 7, condition 6): the sections other than MAIN and
/// PROOFS that change a verdict. FLAGS and NOREFL are empty, so their
/// presence is all there is to compare; SOURCE, PAD and INDEX never change
/// a verdict, and a file with an unknown must-understand section is
/// declined before it gets here.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Flavour {
    pub flags: bool,
    pub norefl: bool,
}

/// The parts of every constant of a file.
#[derive(Debug, Clone, Default)]
pub struct Parts {
    /// In constant order: declarations in order, each declaration's
    /// constants in record order (types, constructors, recursors).
    pub consts: Vec<ConstParts>,
    /// `decl_start[d]..decl_start[d + 1]`: declaration `d`'s constants.
    pub decl_start: Vec<u32>,
    /// (name hash, constant), sorted by name.
    by_name: Vec<(Node, u32)>,
    pub flavour: Flavour,
    /// Names in the file, the anonymous one included (the trailer's).
    pub names: u32,
}

impl Parts {
    pub fn decls(&self) -> usize {
        self.decl_start.len() - 1
    }
    /// The constants declaration `d` declares.
    pub fn decl_consts(&self, d: u32) -> std::ops::Range<u32> {
        self.decl_start[d as usize]..self.decl_start[d as usize + 1]
    }
    /// The declaration declaring constant `c`.
    pub fn decl_of(&self, c: u32) -> u32 {
        (self.decl_start.partition_point(|&s| s <= c) - 1) as u32
    }
    /// The constant of a name, by its hash ([`name_hash`]).
    pub fn lookup(&self, name: &Node) -> Option<u32> {
        let i = self.by_name.partition_point(|(n, _)| n < name);
        self.by_name
            .get(i)
            .filter(|(n, _)| n == name)
            .map(|&(_, c)| c)
    }
}

/// The hash of a name by value, as the exact digest computes it: what
/// [`Parts::lookup`] takes.
pub fn name_hash(n: &[crate::kompot::Component]) -> Node {
    let mut enc = Enc::new();
    let mut h = enc.anon();
    for c in n {
        h = match c {
            crate::kompot::Component::Str(s) => enc.name_str(&h, s.as_bytes()),
            crate::kompot::Component::Num(k) => enc.name_num(&h, *k),
        };
    }
    h
}

/// Whether two constants have equal parts: sig, value, hints.
pub fn equal(a: &ConstParts, b: &ConstParts) -> [bool; 3] {
    [a.sig == b.sig, a.value == b.value, a.hints == b.hints]
}

/// For a constant by name, whether its `sig`, `value` and `hints` are
/// equal in two files; `None` if either file does not declare it.
pub fn compare(s: &Parts, s2: &Parts, name: &[crate::kompot::Component]) -> Option<[bool; 3]> {
    let h = name_hash(name);
    let (a, b) = (s.lookup(&h)?, s2.lookup(&h)?);
    Some(equal(&s.consts[a as usize], &s2.consts[b as usize]))
}

fn hints_node(h: &Hints) -> Node {
    let mut n = [0u8; 16];
    match h {
        Hints::Opaque => n[0] = 1,
        Hints::Abbrev => n[0] = 2,
        Hints::Regular(x) => {
            n[0] = 3;
            n[1..9].copy_from_slice(&x.to_le_bytes());
        }
    }
    n
}

/// The flavour of a framed file.
pub fn flavour(f: &File<'_>) -> Flavour {
    let has = |id| f.sections.iter().any(|s| s.id == id);
    Flavour {
        flags: has(format::SEC_FLAGS),
        norefl: has(format::SEC_NOREFL),
    }
}

/// Runs `job(k)` for every `k < n` on `threads` threads, taking the next
/// index as each finishes (blocks differ in size by orders of magnitude).
/// Each thread's results come back in one vector. On failures, the one of
/// the lowest `k`: a thread stops at its first, and every lower index was
/// taken by a thread that went on, so it is the one one thread would give.
pub(crate) fn par_each<T: Send, S>(
    threads: usize,
    n: usize,
    init: impl Fn() -> S + Sync,
    job: impl Fn(&mut S, usize, &mut Vec<T>) -> Result<(), read::Failure> + Sync,
) -> Result<Vec<T>, read::Failure> {
    let next = AtomicUsize::new(0);
    let run = || -> Result<Vec<T>, (usize, read::Failure)> {
        let mut st = init();
        let mut out = Vec::new();
        loop {
            let k = next.fetch_add(1, Ordering::Relaxed);
            if k >= n {
                return Ok(out);
            }
            job(&mut st, k, &mut out).map_err(|e| (k, e))?;
        }
    };
    let threads = threads.clamp(1, n.max(1));
    if threads == 1 {
        return run().map_err(|(_, e)| e);
    }
    let results: Vec<_> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads).map(|_| sc.spawn(run)).collect();
        hs.into_iter()
            .map(|h| h.join().expect("a worker panicked"))
            .collect()
    });
    let mut all = Vec::new();
    let mut first: Option<(usize, read::Failure)> = None;
    for r in results {
        match r {
            Ok(v) => all.extend(v),
            Err(e) if first.as_ref().is_none_or(|f| e.0 < f.0) => first = Some(e),
            Err(_) => {}
        }
    }
    match first {
        Some((_, e)) => Err(e),
        None => Ok(all),
    }
}

/// `f(i)` for every `i < n`, in order, computed on `threads` threads by
/// chunks taken as each thread finishes one.
pub(crate) fn par_map<T: Copy + Default + Send>(
    threads: usize,
    n: usize,
    f: impl Fn(usize) -> T + Sync,
) -> Vec<T> {
    const CHUNK: usize = 4096;
    let mut out = vec![T::default(); n];
    let threads = threads.clamp(1, n.div_ceil(CHUNK).max(1));
    if threads == 1 {
        out.iter_mut().enumerate().for_each(|(i, x)| *x = f(i));
        return out;
    }
    let chunks = std::sync::Mutex::new(out.chunks_mut(CHUNK).enumerate());
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| loop {
                let Some((k, c)) = chunks.lock().unwrap().next() else {
                    return;
                };
                for (j, x) in c.iter_mut().enumerate() {
                    *x = f(k * CHUNK + j);
                }
            });
        }
    });
    drop(chunks);
    out
}

/// Sorts `v` on `threads` threads: chunks sorted in parallel, then merged
/// pairwise, the pairs of a round in parallel. The order is the one
/// `sort_unstable` gives for distinct items (all of them, here).
pub(crate) fn par_sort<T: Ord + Copy + Send + Sync>(threads: usize, v: &mut Vec<T>) {
    let n = v.len();
    if threads <= 1 || n < 1 << 16 {
        v.sort_unstable();
        return;
    }
    let len = n.div_ceil(threads);
    std::thread::scope(|sc| {
        for c in v.chunks_mut(len) {
            sc.spawn(move || c.sort_unstable());
        }
    });
    let mut src = std::mem::take(v);
    let mut dst = src.clone();
    let mut run = len;
    while run < n {
        std::thread::scope(|sc| {
            for (s, d) in src.chunks(2 * run).zip(dst.chunks_mut(2 * run)) {
                sc.spawn(move || {
                    let (a, b) = s.split_at(run.min(s.len()));
                    let (mut i, mut j) = (0, 0);
                    for x in d.iter_mut() {
                        if j == b.len() || (i < a.len() && a[i] <= b[j]) {
                            *x = a[i];
                            i += 1;
                        } else {
                            *x = b[j];
                            j += 1;
                        }
                    }
                });
            }
        });
        std::mem::swap(&mut src, &mut dst);
        run *= 2;
    }
    *v = src;
}

/// A table filled by several threads at once, each slot written by one
/// thread and read by others only after a synchronization point that
/// follows the write (a barrier, or the end of a scope): what
/// [`by_levels`] guarantees for the slots of its items.
pub(crate) struct Slots<T>(Vec<UnsafeCell<T>>);

// SAFETY: every access goes through `get`/`set`, whose callers promise
// that no slot is written while another thread reads or writes it.
unsafe impl<T: Send> Sync for Slots<T> {}

impl<T: Copy> Slots<T> {
    pub(crate) fn new(n: usize, x: T) -> Slots<T> {
        Slots((0..n).map(|_| UnsafeCell::new(x)).collect())
    }
    /// # Safety
    /// No other thread writes slot `i` meanwhile.
    #[inline]
    pub(crate) unsafe fn get(&self, i: usize) -> T {
        *self.0[i].get()
    }
    /// # Safety
    /// No other thread reads or writes slot `i` meanwhile.
    #[inline]
    pub(crate) unsafe fn set(&self, i: usize, x: T) {
        *self.0[i].get() = x
    }
    pub(crate) fn into_vec(self) -> Vec<T> {
        self.0.into_iter().map(UnsafeCell::into_inner).collect()
    }
}

/// The hashes [`by_levels`] wrote so far, for the job of an item that
/// reads only those of its dependencies.
struct Done<'s>(&'s Slots<Node>);

impl digest::Nodes for Done<'_> {
    fn node(&self, id: u32) -> Node {
        // SAFETY: a dependency's slot, written before (by_levels)
        unsafe { self.0.get(id as usize) }
    }
}

/// Items of [`by_levels`] are taken in segments of this many, in order.
pub(crate) const SEGMENT: usize = 1 << 18;

/// Whether items `i` and `j` of [`by_levels`] are in the same segment
/// of [`SEGMENT`] items.
#[inline]
pub(crate) fn same_segment(i: usize, j: usize) -> bool {
    same_segment_of(SEGMENT, i, j)
}

/// Whether items `i` and `j` are in the same segment of `segment` items.
#[inline]
pub(crate) fn same_segment_of(segment: usize, i: usize, j: usize) -> bool {
    i / segment == j / segment
}

/// Runs `job(state, i)` once for every item `i < level.len()`, where item
/// `i` may read what the jobs of the items it depends on wrote, every one
/// of them of a lower index, and of a lower level if in the same segment
/// ([`same_segment`]): a level is a number above the levels of an item's
/// dependencies in its segment (an expression's depth in it, a
/// declaration's height over the ones it names).
///
/// With one thread, in index order. Otherwise segment by segment, and in a
/// segment level by level: the items of a level are independent, so a
/// level of many items is shared out among the threads by chunks, and a
/// barrier closes it before the next level starts. A run of levels too
/// small to be worth a barrier each is done by one thread in order while
/// the others wait at the barrier after it. Each item's dependencies are
/// finished, by this thread or before a barrier, before its job starts:
/// what a job computes from them does not depend on the number of threads.
///
/// Segments keep what a level reads near what it writes: an item's
/// dependencies are mostly a little before it, and a level across the
/// whole of a big file would read them from all over its tables, out of
/// every cache. In a segment, the items one level reads were mostly
/// written a moment ago.
///
/// A panic in a job does not leave the other threads waiting: every
/// thread stops taking jobs and still passes every barrier, and the panic
/// is raised again once all have stopped.
pub(crate) fn by_levels<S>(
    threads: usize,
    level: &[u32],
    init: impl Fn() -> S + Sync,
    job: impl Fn(&mut S, usize) + Sync,
) {
    by_levels_in(SEGMENT, threads, level, init, job)
}

/// [`by_levels`] with segments of `segment` items (tests take small ones,
/// to cross segments on small inputs).
pub(crate) fn by_levels_in<S>(
    segment: usize,
    threads: usize,
    level: &[u32],
    init: impl Fn() -> S + Sync,
    job: impl Fn(&mut S, usize) + Sync,
) {
    let n = level.len();
    // a level with fewer items than this is not shared out
    let par_min: usize = 2048.min(segment / 4).max(1);
    const CHUNK: usize = 128;
    if threads <= 1 || n < par_min {
        let mut st = init();
        for i in 0..n {
            job(&mut st, i);
        }
        return;
    }
    // per segment, its items by level (a counting sort: by index within a
    // level); steps: (lo, hi, shared) over `order`, consecutive small
    // levels merged
    let mut order = vec![0u32; n];
    let mut steps: Vec<(usize, usize, bool)> = Vec::new();
    let mut start: Vec<usize> = Vec::new();
    for s0 in (0..n).step_by(segment) {
        let seg = &level[s0..(s0 + segment).min(n)];
        let top = seg.iter().copied().max().unwrap_or(0) as usize;
        start.clear();
        start.resize(top + 2, s0);
        for &l in seg {
            start[l as usize + 1] += 1;
        }
        for l in 0..=top {
            start[l + 1] += start[l] - s0;
        }
        let mut at = start.clone();
        for (i, &l) in seg.iter().enumerate() {
            order[at[l as usize]] = (s0 + i) as u32;
            at[l as usize] += 1;
        }
        for l in 0..=top {
            let (lo, hi) = (start[l], start[l + 1]);
            if hi == lo {
                continue;
            }
            let shared = hi - lo >= par_min;
            match steps.last_mut() {
                Some(s) if !shared && !s.2 => s.1 = hi,
                _ => steps.push((lo, hi, shared)),
            }
        }
    }
    drop(start);
    let threads = threads.min(n.div_ceil(CHUNK));
    let next: Vec<AtomicUsize> = steps.iter().map(|s| AtomicUsize::new(s.0)).collect();
    let barrier = std::sync::Barrier::new(threads);
    // the first panic of a job; once set, no thread takes another job
    let failed = std::sync::atomic::AtomicBool::new(false);
    let panic: std::sync::Mutex<Option<Box<dyn std::any::Any + Send>>> = std::sync::Mutex::new(None);
    let (order, steps, next, barrier, init, job, failed, panic) =
        (&order, &steps, &next, &barrier, &init, &job, &failed, &panic);
    std::thread::scope(|sc| {
        for w in 0..threads {
            sc.spawn(move || {
                let mut st = None;
                for (s, &(lo, hi, shared)) in steps.iter().enumerate() {
                    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        let st = st.get_or_insert_with(init);
                        if shared {
                            loop {
                                let a = next[s].fetch_add(CHUNK, Ordering::Relaxed);
                                if a >= hi || failed.load(Ordering::Relaxed) {
                                    break;
                                }
                                for &i in &order[a..(a + CHUNK).min(hi)] {
                                    job(st, i as usize);
                                }
                            }
                        } else if w == 0 && !failed.load(Ordering::Relaxed) {
                            for &i in &order[lo..hi] {
                                job(st, i as usize);
                            }
                        }
                    }));
                    if let Err(e) = r {
                        failed.store(true, Ordering::Relaxed);
                        panic.lock().unwrap_or_else(|p| p.into_inner()).get_or_insert(e);
                    }
                    barrier.wait();
                }
            });
        }
    });
    let first = panic.lock().unwrap_or_else(|p| p.into_inner()).take();
    if let Some(e) = first {
        std::panic::resume_unwind(e);
    }
}

// Lean compares binder names as well as info when it looks up a nested
// occurrence. Keep them throughout inductive blocks, even when numNested
// says zero: it is unchecked input, and a later block can copy these
// constructors. A MAIN node may also occur outside such a block, where
// hygienic renaming should still allow carry. Hash only this sub-DAG a
// second time, in postorder without recursion.
struct InductiveNodes(std::collections::HashMap<u32, Node>);

impl Nodes for InductiveNodes {
    fn node(&self, id: u32) -> Node {
        self.0[&id]
    }
}

fn inductive_nodes(
    bytes: &[u8],
    off: &[u64],
    nm: &[Node],
    lv: &[Node],
    decls: &[read::Decl<'_>],
) -> InductiveNodes {
    let mut enc = Enc::for_inductive_parts();
    let mut nodes = InductiveNodes(Default::default());
    let mut stack = Vec::new();
    for decl in decls {
        let read::Decl::Inductive(ind) = decl else {
            continue;
        };
        stack.extend(ind.types.iter().map(|t| (t.head.ty, false)));
        stack.extend(ind.ctors.iter().map(|c| (c.head.ty, false)));
        for rec in &ind.recs {
            stack.push((rec.head.ty, false));
            stack.extend(rec.rules.iter().map(|r| (r.rhs, false)));
        }
        while let Some((id, ready)) = stack.pop() {
            if nodes.0.contains_key(&id) {
                continue;
            }
            let e = read::main_expr_at(bytes, off[id as usize], id);
            if ready {
                let h = susz_expr(&mut enc, &e, nm, lv, &nodes, &[]);
                nodes.0.insert(id, h);
                continue;
            }
            stack.push((id, true));
            let mut visit = |r: Ref| {
                let Ref::Main(i) = r else { unreachable!() };
                stack.push((i, false));
            };
            match e {
                Expr::App(a, b) | Expr::Lam(_, _, a, b) | Expr::Pi(_, _, a, b) => {
                    visit(a);
                    visit(b);
                }
                Expr::Let(_, a, b, c, _) => {
                    visit(a);
                    visit(b);
                    visit(c);
                }
                Expr::Proj(_, _, x) => visit(x),
                _ => {}
            }
        }
    }
    nodes
}

/// The parts of every constant of a Susz file, reading it with every
/// check of the reader ([`crate::verify`]): MAIN, every proof block with
/// rule P, the trailer's counts, PROOFS' fill. The failure reported is the
/// one `verify` reports, whatever the number of threads.
///
/// MAIN is read once, in one thread (its records are checked in order);
/// the read keeps what the hashes need, and hashes nothing. A name's hash
/// needs its prefix's and an expression's its children's, so names and
/// expressions are hashed after the read, by depth ([`by_levels`]): those
/// of one depth in parallel, an expression read again from its record's
/// offset; levels (few) in order between the two. Then the declarations'
/// sigs (independent of each other) in parallel, then the proof blocks. A
/// hash is a function of what it hashes alone: the order it is computed
/// in changes nothing.
pub fn parts(bytes: &[u8], threads: usize) -> Result<Parts, digest::Error> {
    let f = File::open(bytes)?;
    let mut m = f.main();
    // per name: its prefix and last component, and its depth in its
    // segment (as an expression's, below); the anonymous name first
    let mut names: Vec<(u32, Component<'_>)> = vec![(0, Component::Num(0))];
    let mut name_depth: Vec<u32> = vec![0];
    let mut levels: Vec<read::Level> = vec![read::Level::Param(0)];
    // per MAIN expression: its record's offset and its depth in its
    // segment (one more than its deepest child in the segment, 0 for an
    // expression with none, [`by_levels`])
    let mut off: Vec<u64> = Vec::new();
    let mut depth: Vec<u32> = Vec::new();
    let mut decls: Vec<read::Decl<'_>> = Vec::new();
    let mut decl_start: Vec<u32> = vec![0];
    // (constant, block) of each theorem whose value is in a proof block
    let mut jobs: Vec<(u32, read::BlockRef)> = Vec::new();
    loop {
        let at = m.position();
        let Some(ev) = m.next() else { break };
        match ev? {
            Event::Name { id, prefix, part } => {
                debug_assert_eq!(id as usize, names.len());
                names.push((prefix, part));
                name_depth.push(if same_segment(prefix as usize, id as usize) {
                    name_depth[prefix as usize] + 1
                } else {
                    0
                });
            }
            Event::Level { id, level } => {
                debug_assert_eq!(id as usize, levels.len());
                levels.push(level);
            }
            Event::Expr { id, expr } => {
                debug_assert_eq!(id as usize, off.len());
                off.push(at);
                let d = |x: &Ref| match x {
                    Ref::Main(i) if same_segment(*i as usize, id as usize) => {
                        depth[*i as usize] + 1
                    }
                    Ref::Main(_) => 0,
                    Ref::Block(_) => unreachable!("MAIN refers to MAIN"),
                };
                let x = match &expr {
                    Expr::App(a, b) | Expr::Lam(_, _, a, b) | Expr::Pi(_, _, a, b) => {
                        d(a).max(d(b))
                    }
                    Expr::Let(_, a, b, c, _) => d(a).max(d(b)).max(d(c)),
                    Expr::Proj(_, _, x) => d(x),
                    _ => 0,
                };
                depth.push(x);
            }
            Event::Frontier { .. } => {}
            Event::Decl { decl, .. } => {
                let c0 = *decl_start.last().unwrap();
                let n = match &decl {
                    read::Decl::ThmBlock { block, .. } => {
                        jobs.push((c0, *block));
                        1
                    }
                    read::Decl::Inductive(ind) => {
                        (ind.types.len() + ind.ctors.len() + ind.recs.len()) as u32
                    }
                    _ => 1,
                };
                decl_start.push(c0 + n);
                decls.push(decl);
            }
        }
    }
    let st = m.state();
    // names by depth (a name's hash needs its prefix's)
    let nm: Vec<Node> = {
        let slots = Slots::new(names.len(), [0u8; 16]);
        {
            let (names, slots) = (&names, &slots);
            by_levels(threads, &name_depth, Enc::for_parts, |enc, i| {
                let h = if i == 0 {
                    enc.anon()
                } else {
                    let (prefix, part) = names[i];
                    let p = Done(slots).node(prefix);
                    match part {
                        Component::Str(s) => enc.name_str(&p, s.as_bytes()),
                        Component::Num(k) => enc.name_num(&p, k),
                    }
                };
                // SAFETY: item i's slot, written by its job alone
                unsafe { slots.set(i, h) }
            });
        }
        drop((names, name_depth));
        slots.into_vec()
    };
    let nm = &nm[..];
    // levels, the few there are, in order
    let mut enc = Enc::for_parts();
    let mut lv: Vec<Node> = Vec::with_capacity(levels.len());
    for (i, l) in levels.iter().enumerate() {
        let h = match *l {
            _ if i == 0 => enc.zero(),
            read::Level::Succ(a) => enc.succ(&lv[a as usize]),
            read::Level::Max(a, b) => enc.max(false, &lv[a as usize], &lv[b as usize]),
            read::Level::IMax(a, b) => enc.max(true, &lv[a as usize], &lv[b as usize]),
            read::Level::Param(n) => enc.param(&nm[n as usize]),
        };
        lv.push(h);
    }
    drop(levels);
    let lv = &lv[..];
    let inductive = inductive_nodes(bytes, &off, nm, lv, &decls);
    // MAIN's expressions, by depth
    let ex: Vec<Node> = {
        let slots = Slots::new(off.len(), [0u8; 16]);
        {
            let (off, slots) = (&off, &slots);
            by_levels(threads, &depth, Enc::for_parts, |enc, i| {
                let e = read::main_expr_at(bytes, off[i], i as u32);
                let h = susz_expr(enc, &e, nm, lv, &Done(slots), &[]);
                // SAFETY: item i's slot, written by its job alone
                unsafe { slots.set(i, h) }
            });
        }
        drop((off, depth));
        slots.into_vec()
    };
    let ex = &ex[..];
    // the declarations' constants, by chunks of declarations
    let consts = Slots::new(*decl_start.last().unwrap() as usize, ConstParts::default());
    {
        const CHUNK: usize = 1024;
        let (decls, decl_start, consts) = (&decls, &decl_start, &consts);
        par_each(
            threads,
            decls.len().div_ceil(CHUNK),
            Enc::for_parts,
            |enc, k, _: &mut Vec<()>| {
                for d in k * CHUNK..((k + 1) * CHUNK).min(decls.len()) {
                    let mut c = decl_start[d] as usize;
                    let mut put = |x: ConstParts| {
                        // SAFETY: declaration d's constants, written by
                        // this job alone, read after the scope
                        unsafe { consts.set(c, x) };
                        c += 1;
                    };
                    decl_consts(enc, nm, ex, &inductive, &decls[d], &mut put);
                }
                Ok(())
            },
        )?;
    }
    drop((decls, inductive));
    let mut out = Parts {
        consts: consts.into_vec(),
        decl_start,
        flavour: flavour(&f),
        ..Parts::default()
    };
    let values = par_each(
        threads,
        jobs.len(),
        || (Enc::for_parts(), Vec::new()),
        |(enc, local): &mut (Enc, Vec<Node>), k, res| {
            let (c, b) = jobs[k];
            local.clear();
            for r in Block::new(bytes, st, b) {
                let (_, e) = r?;
                let x = susz_expr(enc, &e, nm, lv, ex, local);
                local.push(x);
            }
            res.push((c, *local.last().expect("a block holds an expression")));
            Ok(())
        },
    )?;
    for (c, v) in values {
        out.consts[c as usize].value = v;
    }
    out.names = f.counts[0];
    out.by_name = out
        .consts
        .iter()
        .enumerate()
        .map(|(c, p)| (p.name, c as u32))
        .collect();
    par_sort(threads, &mut out.by_name);
    Ok(out)
}

/// The constants of one declaration, in record order, to `put`: its sig
/// (a block's for each member), value and hints. A theorem whose value is
/// in a proof block gets its value later.
fn decl_consts(
    enc: &mut Enc,
    nm: &[Node],
    ex: &[Node],
    inductive: &InductiveNodes,
    decl: &read::Decl<'_>,
    put: &mut impl FnMut(ConstParts),
) {
    match decl {
        read::Decl::ThmBlock { head, all, .. } => {
            let d = DeclV::Thm {
                head: susz_head(nm, ex, head),
                value: [0; 16],
                all: list(nm, all),
            };
            put(ConstParts {
                name: nm[head.name as usize],
                sig: enc.sig(&d),
                value: [0; 16],
                hints: [0; 16],
            });
        }
        d => {
            let v = if matches!(d, read::Decl::Inductive(_)) {
                susz_decl(nm, inductive, d, |v| inductive.node(v))
            } else {
                susz_decl(nm, ex, d, |v| ex[v as usize])
            };
            let sig = enc.sig(&v);
            match &v {
                DeclV::Inductive { types, ctors, recs } => {
                    let names = types
                        .iter()
                        .map(|t| &t.head)
                        .chain(ctors.iter().map(|c| &c.head))
                        .chain(recs.iter().map(|r| &r.head));
                    for h in names {
                        put(ConstParts {
                            name: h.name,
                            sig,
                            ..ConstParts::default()
                        });
                    }
                }
                DeclV::Def {
                    head, value, hints, ..
                } => put(ConstParts {
                    name: head.name,
                    sig,
                    value: *value,
                    hints: hints_node(hints),
                }),
                DeclV::Thm { head, value, .. } | DeclV::Opaque { head, value, .. } => {
                    put(ConstParts {
                        name: head.name,
                        sig,
                        value: *value,
                        hints: [0; 16],
                    })
                }
                DeclV::Axiom { head, .. } | DeclV::Quot { head, .. } => put(ConstParts {
                    name: head.name,
                    sig,
                    ..ConstParts::default()
                }),
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Implicit reads

/// For each declaration, the largest `code(name)` over the constants its
/// records name (Kompot section 6, implicit reads): every `const` node and
/// `proj` structure in its types, values (proof block included) and
/// recursor rules' right-hand sides, and the `induct` of its constructors
/// and the `ctor` of its rules. 0 for a declaration that names none.
///
/// `code` is called once per name id (it gets the name's hash), and must
/// not depend on the declaration. Each MAIN expression keeps the largest
/// code below it, computed once, so shared subterms cost nothing more;
/// proof blocks are read in parallel.
pub fn max_named(
    bytes: &[u8],
    threads: usize,
    mut code: impl FnMut(&Node) -> u32,
) -> Result<Vec<u32>, digest::Error> {
    const UNSET: u32 = u32::MAX;
    let f = File::open(bytes)?;
    let mut m = f.main();
    let mut enc = Enc::new();
    let mut nm: Vec<Node> = vec![enc.anon()];
    // a name's code, computed when a constant first names it; codes are
    // below UNSET (the caller's largest is u32::MAX - 1)
    let mut nc: Vec<u32> = vec![UNSET];
    let mut ex: Vec<u32> = Vec::new();
    let mut out: Vec<u32> = Vec::new();
    let mut jobs: Vec<(u32, read::BlockRef)> = Vec::new();
    let mut name_code = |nm: &Vec<Node>, nc: &mut Vec<u32>, n: u32| -> u32 {
        let x = &mut nc[n as usize];
        if *x == UNSET {
            *x = code(&nm[n as usize]).min(UNSET - 1);
        }
        *x
    };
    for ev in m.by_ref() {
        match ev? {
            Event::Name { id, prefix, part } => {
                let p = nm[prefix as usize];
                let h = match part {
                    Component::Str(s) => enc.name_str(&p, s.as_bytes()),
                    Component::Num(k) => enc.name_num(&p, k),
                };
                debug_assert_eq!(id as usize, nm.len());
                nm.push(h);
                nc.push(UNSET);
            }
            Event::Expr { id, expr } => {
                debug_assert_eq!(id as usize, ex.len());
                let r = |x: &Ref| match x {
                    Ref::Main(i) => ex[*i as usize],
                    Ref::Block(_) => unreachable!("MAIN refers to MAIN"),
                };
                let v = match &expr {
                    Expr::Const(n, _) => name_code(&nm, &mut nc, *n),
                    Expr::Proj(n, _, x) => name_code(&nm, &mut nc, *n).max(r(x)),
                    Expr::App(a, b) | Expr::Lam(_, _, a, b) | Expr::Pi(_, _, a, b) => {
                        r(a).max(r(b))
                    }
                    Expr::Let(_, a, b, c, _) => r(a).max(r(b)).max(r(c)),
                    _ => 0,
                };
                ex.push(v);
            }
            Event::Level { .. } | Event::Frontier { .. } => {}
            Event::Decl { index, decl, .. } => {
                use read::Decl as D;
                let e = |i: u32| ex[i as usize];
                let v = match &decl {
                    D::Axiom { head, .. } | D::Quot { head, .. } => e(head.ty),
                    D::Defn { head, value, .. }
                    | D::Thm { head, value, .. }
                    | D::Opaque { head, value, .. } => e(head.ty).max(e(*value)),
                    D::ThmBlock { head, block, .. } => {
                        jobs.push((index, *block));
                        e(head.ty)
                    }
                    D::Inductive(ind) => {
                        let mut v = 0;
                        for t in &ind.types {
                            v = v.max(e(t.head.ty));
                        }
                        for c in &ind.ctors {
                            v = v.max(e(c.head.ty)).max(name_code(&nm, &mut nc, c.induct));
                        }
                        for r in &ind.recs {
                            v = v.max(e(r.head.ty));
                            for x in &r.rules {
                                v = v.max(e(x.rhs)).max(name_code(&nm, &mut nc, x.ctor));
                            }
                        }
                        v
                    }
                };
                out.push(v);
            }
        }
    }
    let st = m.state();
    // a block's constants and projections are coded from names in its
    // frontier: code every name a block may use first, in this thread
    for &n in st.frontier[0].iter() {
        name_code(&nm, &mut nc, n);
    }
    let (nc, ex) = (&nc, &ex);
    let vals = par_each(
        threads,
        jobs.len(),
        Vec::new,
        |local: &mut Vec<u32>, k, res| {
            let (d, b) = jobs[k];
            local.clear();
            for r in Block::new(bytes, st, b).without_rule_p() {
                let (_, e) = r?;
                let r = |x: &Ref| match x {
                    Ref::Main(i) => ex[*i as usize],
                    Ref::Block(j) => local[*j as usize],
                };
                let v = match &e {
                    Expr::Const(n, _) => nc[*n as usize],
                    Expr::Proj(n, _, x) => nc[*n as usize].max(r(x)),
                    Expr::App(a, b) | Expr::Lam(_, _, a, b) | Expr::Pi(_, _, a, b) => {
                        r(a).max(r(b))
                    }
                    Expr::Let(_, a, b, c, _) => r(a).max(r(b)).max(r(c)),
                    _ => 0,
                };
                local.push(v);
            }
            res.push((d, local.iter().copied().max().unwrap_or(0)));
            Ok(())
        },
    )?;
    for (d, v) in vals {
        let x = &mut out[d as usize];
        *x = (*x).max(v);
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Names of records (Kompot section 6.1)

/// A name a record names that no declaration of the file declares.
pub const UNDECLARED: u32 = u32::MAX;

/// Per declaration, a sorted list of declarations (or [`UNDECLARED`]).
#[derive(Debug, Clone, Default)]
pub struct Lists {
    start: Vec<u64>,
    items: Vec<u32>,
}

impl Lists {
    pub fn get(&self, d: u32) -> &[u32] {
        &self.items[self.start[d as usize] as usize..self.start[d as usize + 1] as usize]
    }
    pub fn len(&self) -> usize {
        self.start.len().saturating_sub(1)
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    /// Entries in all lists.
    pub fn total(&self) -> usize {
        self.items.len()
    }
}

/// The names of each declaration's records (Kompot section 6.1), as the
/// declarations that declare them, [`UNDECLARED`] for a name no
/// declaration declares: `sig`, the sig names (types; for an inductive
/// block every record, rules and name fields included), and `val`, the
/// value names (a value, a proof block). A declaration's own names are
/// listed too.
#[derive(Debug, Clone, Default)]
pub struct Named {
    pub sig: Lists,
    pub val: Lists,
    /// Per declaration, its kind byte ([`read::Decl::kind`]).
    pub kinds: Vec<u8>,
    /// Per declaration, the literals in its records: [`LIT_NAT_SIG`],
    /// [`LIT_STR_SIG`], [`LIT_BYTE_ARRAY_SIG`] (sig names' records),
    /// [`LIT_NAT_VAL`], [`LIT_STR_VAL`], [`LIT_BYTE_ARRAY_VAL`] (value, proof block).
    pub lits: Vec<u8>,
}

/// [`Named::lits`]: a Nat literal in the records of the sig names.
pub const LIT_NAT_SIG: u8 = 1;
/// [`Named::lits`]: a String literal in the records of the sig names.
pub const LIT_STR_SIG: u8 = 2;
/// [`Named::lits`]: a Nat literal in the value (or proof block).
pub const LIT_NAT_VAL: u8 = 4;
/// [`Named::lits`]: a String literal in the value (or proof block).
pub const LIT_STR_VAL: u8 = 8;
/// [`Named::lits`]: a ByteArray literal in the records of the sig names.
pub const LIT_BYTE_ARRAY_SIG: u8 = 16;
/// [`Named::lits`]: a ByteArray literal in the value (or proof block).
pub const LIT_BYTE_ARRAY_VAL: u8 = LIT_BYTE_ARRAY_SIG << 2;

/// What a walk of terms has met already ([`Terms::walk`]).
pub trait Seen {
    /// Marks MAIN expression `e`; false if it was marked before.
    fn mark(&mut self, e: u32) -> bool;
}

/// [`Seen`] by a stamp per MAIN expression: for walking every declaration.
pub struct Stamps {
    stamp: Vec<u32>,
    gen: u32,
}

impl Stamps {
    pub fn new(exprs: usize) -> Stamps {
        Stamps { stamp: vec![0; exprs], gen: 0 }
    }
    fn next(&mut self) {
        self.gen = self.gen.wrapping_add(1);
        if self.gen == 0 {
            self.stamp.iter_mut().for_each(|x| *x = 0);
            self.gen = 1;
        }
    }
}

impl Seen for Stamps {
    fn mark(&mut self, e: u32) -> bool {
        let s = &mut self.stamp[e as usize];
        if *s == self.gen {
            return false;
        }
        *s = self.gen;
        true
    }
}

impl Seen for std::collections::HashSet<u32, BuildFx> {
    fn mark(&mut self, e: u32) -> bool {
        self.insert(e)
    }
}

/// A multiplicative hash of u32 keys, for small sets of ids.
#[derive(Default, Clone, Copy)]
pub struct BuildFx;

pub struct Fx(u64);

impl std::hash::Hasher for Fx {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0.rotate_left(5) ^ b as u64).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
        }
    }
    fn write_u32(&mut self, i: u32) {
        self.0 = (self.0.rotate_left(5) ^ i as u64).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }
}

impl std::hash::BuildHasher for BuildFx {
    type Hasher = Fx;
    fn build_hasher(&self) -> Fx {
        Fx(0)
    }
}

/// The names and literals of proof block `b`'s records: `name` gets the
/// name id of every constant and projection, `main` every MAIN expression
/// a record refers to. Returns the unshifted literal bits of [`Terms::walk`].
pub fn block_refs(
    bytes: &[u8],
    st: &read::State,
    b: read::BlockRef,
    mut name: impl FnMut(u32),
    mut main: impl FnMut(u32),
) -> Result<u8, read::Failure> {
    let mut lit = 0u8;
    for rec in Block::new(bytes, st, b).without_rule_p() {
        let (_, e) = rec?;
        let mut root = |x: &Ref| {
            if let Ref::Main(i) = x {
                main(*i)
            }
        };
        match &e {
            Expr::Const(n, _) => name(*n),
            Expr::Proj(n, _, x) => {
                name(*n);
                root(x)
            }
            Expr::App(a, b) | Expr::Lam(_, _, a, b) | Expr::Pi(_, _, a, b) => {
                root(a);
                root(b)
            }
            Expr::Let(_, a, b, c, _) => {
                root(a);
                root(b);
                root(c)
            }
            Expr::Nat(_) => lit |= LIT_NAT_SIG,
            Expr::Str(_) => lit |= LIT_STR_SIG,
            Expr::ByteArray(_) => lit |= LIT_BYTE_ARRAY_SIG,
            _ => {}
        }
    }
    Ok(lit)
}

/// The declaration of S that declares `name` (a name of string
/// components), if one does, by the reader's canonical names.
pub fn declaring(bytes: &[u8], st: &read::State, name: &[&str]) -> Option<u32> {
    let mut c = crate::canon::ANON;
    for s in name {
        c = st.canon.find(bytes, c, crate::canon::Part::Str(s.as_bytes()))?;
    }
    st.canon_decl.get(c as usize).copied().filter(|&d| d != UNDECLARED)
}

/// MAIN read once for the names of records ([`named`], and
/// [`crate::allow::FileSource`]): per MAIN expression its name and
/// children, per declaration its roots and name fields.
pub struct Terms<'b> {
    bytes: &'b [u8],
    st: read::State,
    // Per MAIN expression: its name (or NO), then up to three children.
    // A literal has no first child and keeps its bit in the last slot.
    ex: Vec<[u32; 4]>,
    // per declaration: sig roots, sig name fields, value roots (MAIN ids
    // and name ids, flat), and its proof block
    flat: Vec<u32>,
    ends: Vec<[u64; 3]>,
    blocks: Vec<Option<read::BlockRef>>,
    /// Per declaration, its kind byte ([`read::Decl::kind`]).
    pub kinds: Vec<u8>,
    /// Per declaration, its first constant; then the number of constants.
    pub consts: Vec<u32>,
    // name id -> declaring declaration
    name_decl: Vec<u32>,
}

const NO: u32 = u32::MAX;

impl<'b> Terms<'b> {
    /// Reads MAIN of `bytes` (one thread), with the reader's checks.
    pub fn read(bytes: &'b [u8]) -> Result<Terms<'b>, digest::Error> {
        let f = File::open(bytes)?;
        let mut m = f.main();
        let mut ex: Vec<[u32; 4]> = Vec::new();
        let mut flat: Vec<u32> = Vec::new();
        let mut ends: Vec<[u64; 3]> = Vec::new();
        let mut blocks: Vec<Option<read::BlockRef>> = Vec::new();
        let mut kinds: Vec<u8> = Vec::new();
        let mut consts: Vec<u32> = vec![0];
        let r = |x: &Ref| match x {
            Ref::Main(i) => *i,
            Ref::Block(_) => unreachable!("MAIN refers to MAIN"),
        };
        for ev in m.by_ref() {
            match ev? {
                Event::Expr { id, expr } => {
                    debug_assert_eq!(id as usize, ex.len());
                    ex.push(match &expr {
                        Expr::Const(n, _) => [*n, NO, NO, NO],
                        Expr::Proj(n, _, x) => [*n, r(x), NO, NO],
                        Expr::App(a, b) | Expr::Lam(_, _, a, b) | Expr::Pi(_, _, a, b) => {
                            [NO, r(a), r(b), NO]
                        }
                        Expr::Let(_, a, b, c, _) => [NO, r(a), r(b), r(c)],
                        Expr::Nat(_) => [NO, NO, NO, LIT_NAT_SIG as u32],
                        Expr::Str(_) => [NO, NO, NO, LIT_STR_SIG as u32],
                        Expr::ByteArray(_) => [NO, NO, NO, LIT_BYTE_ARRAY_SIG as u32],
                        _ => [NO; 4],
                    });
                }
                Event::Decl { decl, .. } => {
                    use read::Decl as D;
                    kinds.push(decl.kind());
                    let mut block = None;
                    let mut e = [0u64; 3];
                    let mut n = 1;
                    match &decl {
                        D::Axiom { head, .. } | D::Quot { head, .. } => {
                            flat.push(head.ty);
                            e[0] = flat.len() as u64;
                            e[1] = e[0];
                        }
                        D::Defn { head, value, .. }
                        | D::Thm { head, value, .. }
                        | D::Opaque { head, value, .. } => {
                            flat.push(head.ty);
                            e[0] = flat.len() as u64;
                            e[1] = e[0];
                            flat.push(*value);
                        }
                        D::ThmBlock { head, block: b, .. } => {
                            flat.push(head.ty);
                            e[0] = flat.len() as u64;
                            e[1] = e[0];
                            block = Some(*b);
                        }
                        D::Inductive(ind) => {
                            n = (ind.types.len() + ind.ctors.len() + ind.recs.len()) as u32;
                            for t in &ind.types {
                                flat.push(t.head.ty);
                            }
                            for c in &ind.ctors {
                                flat.push(c.head.ty);
                            }
                            for x in &ind.recs {
                                flat.push(x.head.ty);
                                for rule in &x.rules {
                                    flat.push(rule.rhs);
                                }
                            }
                            e[0] = flat.len() as u64;
                            for t in &ind.types {
                                flat.extend(t.all.iter());
                                flat.extend(t.ctors.iter());
                            }
                            for c in &ind.ctors {
                                flat.push(c.induct);
                            }
                            for x in &ind.recs {
                                flat.extend(x.all.iter());
                                for rule in &x.rules {
                                    flat.push(rule.ctor);
                                }
                            }
                            e[1] = flat.len() as u64;
                        }
                    }
                    e[2] = flat.len() as u64;
                    ends.push(e);
                    blocks.push(block);
                    consts.push(consts.last().unwrap() + n);
                }
                _ => {}
            }
        }
        let st = m.into_state();
        let name_decl: Vec<u32> = st
            .name_canon
            .iter()
            .map(|&c| st.canon_decl.get(c as usize).copied().unwrap_or(UNDECLARED))
            .collect();
        Ok(Terms { bytes, st, ex, flat, ends, blocks, kinds, consts, name_decl })
    }

    /// Declarations.
    pub fn decls(&self) -> usize {
        self.ends.len()
    }

    /// MAIN expressions.
    pub fn exprs(&self) -> usize {
        self.ex.len()
    }

    /// The file's bytes.
    pub fn bytes(&self) -> &'b [u8] {
        self.bytes
    }

    /// What MAIN defined.
    pub fn state(&self) -> &read::State {
        &self.st
    }

    /// The declarations that declaration `d`'s records name, into `out`
    /// (sorted, without duplicates, [`UNDECLARED`] for a name no
    /// declaration declares): of its sig (`value` false: the types, and
    /// an inductive's rules and name fields) or of its value (or proof
    /// block). Returns the literal bits of those records
    /// ([`LIT_NAT_SIG`], [`LIT_STR_SIG`], [`LIT_BYTE_ARRAY_SIG`], shifted
    /// left by 2 by the caller for the value).
    pub fn walk(
        &self,
        d: u32,
        value: bool,
        seen: &mut impl Seen,
        stack: &mut Vec<u32>,
        out: &mut Vec<u32>,
    ) -> Result<u8, read::Failure> {
        let d = d as usize;
        let begin = if d == 0 { 0 } else { self.ends[d - 1][2] } as usize;
        let [e0, e1, e2] = self.ends[d].map(|x| x as usize);
        let (roots, names, block) = if value {
            (&self.flat[e1..e2], &[][..], self.blocks[d])
        } else {
            (&self.flat[begin..e0], &self.flat[e0..e1], None)
        };
        let mut lit = 0u8;
        out.clear();
        stack.clear();
        stack.extend_from_slice(roots);
        for &n in names {
            out.push(self.name_decl[n as usize]);
        }
        if let Some(b) = block {
            let nd = &self.name_decl;
            lit |= block_refs(self.bytes, &self.st, b, |n| out.push(nd[n as usize]), |i| {
                stack.push(i)
            })?;
        }
        while let Some(e) = stack.pop() {
            if !seen.mark(e) {
                continue;
            }
            let [n, a, b, c] = self.ex[e as usize];
            if a == NO && c != NO {
                lit |= c as u8;
                continue;
            }
            if n != NO {
                out.push(self.name_decl[n as usize]);
            }
            for x in [a, b, c] {
                if x != NO {
                    stack.push(x);
                }

            }
        }
        out.sort_unstable();
        out.dedup();
        Ok(lit)
    }
}

/// The names of every declaration's records, for `carry`'s closure.
/// Reads MAIN in one thread ([`Terms::read`]); each declaration's terms
/// are walked in parallel (`threads`, [`Terms::walk`]), proof blocks
/// included.
pub fn named(bytes: &[u8], threads: usize) -> Result<Named, digest::Error> {
    let t = Terms::read(bytes)?;
    let nd = t.decls();
    const CHUNK: usize = 256;
    let jobs = nd.div_ceil(CHUNK);
    let t = &t;
    // per chunk: (chunk, sig lists, value lists, each (lengths, items),
    // literal bits)
    type Part = (usize, Vec<u32>, Vec<u32>, Vec<u32>, Vec<u32>, Vec<u8>);
    let parts = par_each(
        threads,
        jobs,
        || (Stamps::new(t.exprs()), Vec::<u32>::new(), Vec::<u32>::new()),
        |(seen, stack, out): &mut (Stamps, Vec<u32>, Vec<u32>), k, res: &mut Vec<Part>| {
            let (mut sl, mut si, mut vl, mut vi) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
            let mut lits = Vec::new();
            let lo = k * CHUNK;
            let hi = (lo + CHUNK).min(nd);
            for d in lo..hi {
                let mut lit = 0u8;
                for (value, lens, items, shift) in
                    [(false, &mut sl, &mut si, 0), (true, &mut vl, &mut vi, 2)]
                {
                    seen.next();
                    lit |= t.walk(d as u32, value, seen, stack, out)? << shift;
                    lens.push(out.len() as u32);
                    items.extend_from_slice(out);
                }
                lits.push(lit);
            }
            res.push((k, sl, si, vl, vi, lits));
            Ok(())
        },
    )?;
    let mut parts = parts;
    parts.sort_unstable_by_key(|p| p.0);
    let mut named = Named {
        sig: Lists {
            start: vec![0],
            items: Vec::new(),
        },
        val: Lists {
            start: vec![0],
            items: Vec::new(),
        },
        kinds: t.kinds.clone(),
        lits: Vec::with_capacity(nd),
    };
    for (_, sl, si, vl, vi, lits) in parts {
        named.lits.extend(lits);
        for (lists, lens, items) in [(&mut named.sig, sl, si), (&mut named.val, vl, vi)] {
            for l in lens {
                let s = *lists.start.last().unwrap();
                lists.start.push(s + l as u64);
            }
            lists.items.extend(items);
        }
    }
    Ok(named)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicBool;

    /// Levels as a file gives them: each item depends on a few before it,
    /// its level one above theirs in its segment.
    fn levels(n: usize, segment: usize) -> (Vec<u32>, Vec<Vec<usize>>) {
        let mut level = vec![0u32; n];
        let mut deps = vec![Vec::new(); n];
        for i in 0..n {
            for d in [1, 3, 7 + i % 13, 300] {
                if d <= i {
                    deps[i].push(i - d);
                }
            }
            level[i] = deps[i]
                .iter()
                .filter(|&&j| same_segment_of(segment, i, j))
                .map(|&j| level[j] + 1)
                .max()
                .unwrap_or(0);
        }
        (level, deps)
    }

    #[test]
    fn by_levels_runs_every_item_after_its_dependencies_across_segments() {
        for (segment, threads) in [(512, 4), (1000, 3), (SEGMENT, 4)] {
            let n = 5 * segment.min(4096) + 77;
            let (level, deps) = levels(n, segment);
            let done: Vec<AtomicBool> = (0..n).map(|_| AtomicBool::new(false)).collect();
            let late = AtomicBool::new(false);
            let runs = AtomicUsize::new(0);
            by_levels_in(segment, threads, &level, || (), |_, i| {
                if deps[i].iter().any(|&j| !done[j].load(Ordering::SeqCst)) {
                    late.store(true, Ordering::SeqCst);
                }
                runs.fetch_add(1, Ordering::SeqCst);
                done[i].store(true, Ordering::SeqCst);
            });
            assert!(!late.load(Ordering::SeqCst), "segment {segment}: a job before its dependency");
            assert_eq!(runs.load(Ordering::SeqCst), n);
            assert!(done.iter().all(|x| x.load(Ordering::SeqCst)));
        }
    }

    #[test]
    fn a_panicking_job_fails_by_levels_and_hangs_no_thread() {
        let (level, _) = levels(4 * 512 + 9, 512);
        let r = std::panic::catch_unwind(|| {
            by_levels_in(512, 4, &level, || (), |_, i| {
                if i == 1500 {
                    panic!("job 1500");
                }
            })
        });
        let e = r.expect_err("the panic is raised again");
        assert_eq!(e.downcast_ref::<&str>(), Some(&"job 1500"));
    }

    #[test]
    fn par_sort_sorts_as_sort_unstable() {
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        let v: Vec<(u64, u32)> = (0..200_003u32)
            .map(|i| {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                (x % 50_000, i)
            })
            .collect();
        let mut want = v.clone();
        want.sort_unstable();
        for t in [1, 2, 3, 5, 8] {
            let mut got = v.clone();
            par_sort(t, &mut got);
            assert_eq!(got, want, "{t} threads");
        }
    }
}
