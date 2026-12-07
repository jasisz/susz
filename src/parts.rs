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
//! out because no kernel reads them ([`Enc::for_parts`]).
//!
//! MAIN is read in one thread (each expression's hash needs the ones it
//! refers to); proof blocks, most of a big file, are hashed in parallel.

use crate::digest::{
    self, g, list, susz_decl, susz_expr, susz_head, DeclV, Enc, Hints, Node, Paged,
};
use crate::format;
use crate::read::{self, Block, Component, Event, Expr, File, Ref};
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

/// The parts of every constant of a Susz file, reading it with every
/// check of the reader ([`crate::verify`]): MAIN, every proof block with
/// rule P, the trailer's counts, PROOFS' fill. The failure reported is the
/// one `verify` reports, whatever the number of threads.
pub fn parts(bytes: &[u8], threads: usize) -> Result<Parts, digest::Error> {
    let f = File::open(bytes)?;
    let mut m = f.main();
    let mut enc = Enc::for_parts();
    let mut nm: Paged<Node> = Paged::new();
    let mut ex: Paged<Node> = Paged::new();
    let mut lv: Paged<Node> = Paged::new();
    let _ = nm.set(0, enc.anon());
    let _ = lv.set(0, enc.zero());
    let mut out = Parts {
        flavour: flavour(&f),
        decl_start: vec![0],
        ..Parts::default()
    };
    // (constant, block) of each theorem whose value is in a proof block
    let mut jobs: Vec<(u32, read::BlockRef)> = Vec::new();
    for ev in m.by_ref() {
        match ev? {
            Event::Name { id, prefix, part } => {
                let p = g(&nm, prefix);
                let h = match part {
                    Component::Str(s) => enc.name_str(&p, s.as_bytes()),
                    Component::Num(k) => enc.name_num(&p, k),
                };
                let _ = nm.set(id as u64, h);
            }
            Event::Level { id, level } => {
                let h = match level {
                    read::Level::Succ(a) => enc.succ(&g(&lv, a)),
                    read::Level::Max(a, b) => enc.max(false, &g(&lv, a), &g(&lv, b)),
                    read::Level::IMax(a, b) => enc.max(true, &g(&lv, a), &g(&lv, b)),
                    read::Level::Param(n) => enc.param(&g(&nm, n)),
                };
                let _ = lv.set(id as u64, h);
            }
            Event::Expr { id, expr } => {
                let h = susz_expr(&mut enc, &expr, &nm, &lv, &ex, &[]);
                let _ = ex.set(id as u64, h);
            }
            Event::Frontier { .. } => {}
            Event::Decl { decl, .. } => {
                let c0 = out.consts.len() as u32;
                match &decl {
                    read::Decl::ThmBlock { head, block, all } => {
                        let d = DeclV::Thm {
                            head: susz_head(&nm, &ex, head),
                            value: [0; 16],
                            all: list(&nm, all),
                        };
                        out.consts.push(ConstParts {
                            name: g(&nm, head.name),
                            sig: enc.sig(&d),
                            value: [0; 16],
                            hints: [0; 16],
                        });
                        jobs.push((c0, *block));
                    }
                    d => {
                        let v = susz_decl(&nm, &ex, d, |v| g(&ex, v));
                        let sig = enc.sig(&v);
                        match &v {
                            DeclV::Inductive { types, ctors, recs } => {
                                let names = types
                                    .iter()
                                    .map(|t| &t.head)
                                    .chain(ctors.iter().map(|c| &c.head))
                                    .chain(recs.iter().map(|r| &r.head));
                                for h in names {
                                    out.consts.push(ConstParts {
                                        name: h.name,
                                        sig,
                                        ..ConstParts::default()
                                    });
                                }
                            }
                            DeclV::Def {
                                head, value, hints, ..
                            } => out.consts.push(ConstParts {
                                name: head.name,
                                sig,
                                value: *value,
                                hints: hints_node(hints),
                            }),
                            DeclV::Thm { head, value, .. } | DeclV::Opaque { head, value, .. } => {
                                out.consts.push(ConstParts {
                                    name: head.name,
                                    sig,
                                    value: *value,
                                    hints: [0; 16],
                                })
                            }
                            DeclV::Axiom { head, .. } | DeclV::Quot { head, .. } => {
                                out.consts.push(ConstParts {
                                    name: head.name,
                                    sig,
                                    ..ConstParts::default()
                                })
                            }
                        }
                    }
                }
                out.decl_start.push(out.consts.len() as u32);
            }
        }
    }
    let st = m.state();
    let values = par_each(
        threads,
        jobs.len(),
        || (Enc::for_parts(), Vec::new()),
        |(enc, local): &mut (Enc, Vec<Node>), k, res| {
            let (c, b) = jobs[k];
            local.clear();
            for r in Block::new(bytes, st, b) {
                let (_, e) = r?;
                let x = susz_expr(enc, &e, &nm, &lv, &ex, local);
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
    out.by_name.sort_unstable();
    Ok(out)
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
                    Expr::Let(_, a, b, c) => r(a).max(r(b)).max(r(c)),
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
                    Expr::Let(_, a, b, c) => r(a).max(r(b)).max(r(c)),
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
    /// [`LIT_STR_SIG`] (sig names' records), [`LIT_NAT_VAL`],
    /// [`LIT_STR_VAL`] (value, proof block).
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

/// The names of every declaration's records, for `carry`'s closure.
/// Reads MAIN in one thread; each declaration's terms are walked in
/// parallel (`threads`), proof blocks included.
pub fn named(bytes: &[u8], threads: usize) -> Result<Named, digest::Error> {
    const NO: u32 = u32::MAX;
    // in `ex`'s name slot: a literal, not a name
    const NAT: u32 = u32::MAX - 1;
    const STR: u32 = u32::MAX - 2;
    let f = File::open(bytes)?;
    let mut m = f.main();
    // per MAIN expression: its name (or NO), then up to three children
    let mut ex: Vec<[u32; 4]> = Vec::new();
    // per declaration: sig roots, sig name fields, value roots (MAIN ids
    // and name ids, flat), and its proof block
    let mut flat: Vec<u32> = Vec::new();
    let mut ends: Vec<[u64; 3]> = Vec::new();
    let mut blocks: Vec<Option<read::BlockRef>> = Vec::new();
    let mut kinds: Vec<u8> = Vec::new();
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
                    Expr::Let(_, a, b, c) => [NO, r(a), r(b), r(c)],
                    Expr::Nat(_) => [NAT, NO, NO, NO],
                    Expr::Str(_) => [STR, NO, NO, NO],
                    _ => [NO; 4],
                });
            }
            Event::Decl { decl, .. } => {
                use read::Decl as D;
                kinds.push(decl.kind());
                let mut block = None;
                let mut e = [0u64; 3];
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
            }
            _ => {}
        }
    }
    let st = m.state();
    // name id -> declaring declaration
    let name_decl: Vec<u32> = st
        .name_canon
        .iter()
        .map(|&c| st.canon_decl.get(c as usize).copied().unwrap_or(UNDECLARED))
        .collect();
    let nd = ends.len();
    let nex = ex.len();
    const CHUNK: usize = 256;
    let jobs = nd.div_ceil(CHUNK);
    let (ex, flat, ends, blocks, name_decl) = (&ex, &flat, &ends, &blocks, &name_decl);
    // per chunk: (chunk, sig lists, value lists, each (lengths, items),
    // literal bits)
    type Part = (usize, Vec<u32>, Vec<u32>, Vec<u32>, Vec<u32>, Vec<u8>);
    let parts = par_each(
        threads,
        jobs,
        || (vec![0u32; nex], 0u32, Vec::<u32>::new(), Vec::<u32>::new()),
        |(stamp, gen, stack, out): &mut (Vec<u32>, u32, Vec<u32>, Vec<u32>),
         k,
         res: &mut Vec<Part>| {
            let (mut sl, mut si, mut vl, mut vi) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
            let mut lits = Vec::new();
            let lo = k * CHUNK;
            let hi = (lo + CHUNK).min(nd);
            for d in lo..hi {
                let begin = if d == 0 { 0 } else { ends[d - 1][2] } as usize;
                let [e0, e1, e2] = ends[d].map(|x| x as usize);
                let mut lit = 0u8;
                for (roots, names, block, lens, items, shift) in [
                    (&flat[begin..e0], &flat[e0..e1], None, &mut sl, &mut si, 0),
                    (&flat[e1..e2], &[][..], blocks[d], &mut vl, &mut vi, 2),
                ] {
                    *gen = gen.wrapping_add(1);
                    if *gen == 0 {
                        stamp.iter_mut().for_each(|x| *x = 0);
                        *gen = 1;
                    }
                    out.clear();
                    stack.clear();
                    stack.extend_from_slice(roots);
                    for &n in names {
                        out.push(name_decl[n as usize]);
                    }
                    if let Some(b) = block {
                        for rec in Block::new(bytes, st, b).without_rule_p() {
                            let (_, e) = rec?;
                            let mut root = |x: &Ref| {
                                if let Ref::Main(i) = x {
                                    stack.push(*i)
                                }
                            };
                            match &e {
                                Expr::Const(n, _) => out.push(name_decl[*n as usize]),
                                Expr::Proj(n, _, x) => {
                                    out.push(name_decl[*n as usize]);
                                    root(x)
                                }
                                Expr::App(a, b) | Expr::Lam(_, _, a, b) | Expr::Pi(_, _, a, b) => {
                                    root(a);
                                    root(b)
                                }
                                Expr::Let(_, a, b, c) => {
                                    root(a);
                                    root(b);
                                    root(c)
                                }
                                Expr::Nat(_) => lit |= LIT_NAT_SIG << shift,
                                Expr::Str(_) => lit |= LIT_STR_SIG << shift,
                                _ => {}
                            }
                        }
                    }
                    while let Some(e) = stack.pop() {
                        let s = &mut stamp[e as usize];
                        if *s == *gen {
                            continue;
                        }
                        *s = *gen;
                        let [n, a, b, c] = ex[e as usize];
                        if n == NAT {
                            lit |= LIT_NAT_SIG << shift;
                        } else if n == STR {
                            lit |= LIT_STR_SIG << shift;
                        } else if n != NO {
                            out.push(name_decl[n as usize]);
                        }
                        for x in [a, b, c] {
                            if x != NO {
                                stack.push(x);
                            }
                        }
                    }
                    out.sort_unstable();
                    out.dedup();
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
        kinds,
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
