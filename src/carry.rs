//! `carry` (Kompot section 7): from a Kompot file K of Susz file S, the
//! Kompot file K' of a new export S' that says which declarations need not
//! be checked again (outcome 5) and which must be (outcome 6). No kernel:
//! only K's traces, the names of both files' records (the closure of
//! section 6.1, the static key of section 7.2) and the parts of both
//! files' constants. Two layers: a declaration carries by its trace, or
//! else by its static key.

use crate::digest;
use crate::kompot::{self, Binding, Counts, Kompot, Outcome, Part, Trace};
use crate::parts::{self, Named, Parts};
use crate::read;
use crate::statickey::{self, Keys};
use std::fmt;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// Why a declaration of S is not carried, the first reason found, in the
/// order of section 7's conditions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Reason {
    /// S and S' are checked by different rules (condition 6).
    Flavour,
    /// Not accepted (condition 2).
    Outcome,
    /// Its check used work done for another declaration (condition 2).
    Uncarryable,
    /// Its producer chose not to carry it (condition 2).
    Recheck,
    /// It has no trace (flag bit 2): only its static key can carry it.
    Untraced,
    /// S' does not declare its first name first in a declaration.
    Gone,
    /// What it declares differs: names, their order, or a part
    /// (condition 3).
    OwnChanged,
    /// A name of its closure or a listed read is not declared before it
    /// in S (condition 4, fail closed).
    Undeclared,
    /// A built-in it found absent is declared before it now (condition 5).
    AbsentPresent,
    /// A constant it lists as read is gone from S', or declared after it.
    ReadMissing,
    /// A part it lists as read differs (condition 4).
    ReadChanged(Part),
    /// A constant of its closure is gone from S' or declared after it.
    NamedMissing,
    /// The sig of a constant of its closure differs.
    NamedChanged,
}

impl Reason {
    pub const ALL: [Reason; 15] = [
        Reason::Flavour,
        Reason::Outcome,
        Reason::Uncarryable,
        Reason::Recheck,
        Reason::Untraced,
        Reason::Gone,
        Reason::OwnChanged,
        Reason::Undeclared,
        Reason::AbsentPresent,
        Reason::ReadMissing,
        Reason::ReadChanged(Part::Sig),
        Reason::ReadChanged(Part::Value),
        Reason::ReadChanged(Part::Hints),
        Reason::NamedMissing,
        Reason::NamedChanged,
    ];
    pub fn index(self) -> usize {
        Reason::ALL.iter().position(|r| *r == self).unwrap()
    }
    pub fn name(self) -> &'static str {
        match self {
            Reason::Flavour => "flavour differs (FLAGS, NOREFL)",
            Reason::Outcome => "not accepted",
            Reason::Uncarryable => "uncarryable",
            Reason::Recheck => "recheck (the producer's choice)",
            Reason::Untraced => "no trace",
            Reason::Gone => "not declared first in S'",
            Reason::OwnChanged => "own content changed",
            Reason::Undeclared => "closure names what S does not declare before it",
            Reason::AbsentPresent => "absent built-in now present",
            Reason::ReadMissing => "listed read missing or declared after",
            Reason::ReadChanged(Part::Sig) => "listed read changed: sig",
            Reason::ReadChanged(Part::Value) => "listed read changed: value",
            Reason::ReadChanged(Part::Hints) => "listed read changed: hints",
            Reason::NamedMissing => "closure constant missing or declared after",
            Reason::NamedChanged => "closure constant changed: sig",
        }
    }
}

/// What a carry did, and how long its steps took.
#[derive(Debug, Clone, Default)]
pub struct Summary {
    /// Declarations of S: carried (by either layer), and not carried by
    /// the trace, by reason (those the static key carried included).
    pub decls: u64,
    pub carried: u64,
    pub by_reason: [u64; 15],
    /// Carried by the trace; by the static key only (the trace did not
    /// carry them); what the static key alone would carry (for
    /// comparison), and how many of S's definitions, theorems and opaques
    /// have no key in S.
    pub carried_trace: u64,
    pub carried_static: u64,
    pub static_alone: u64,
    pub no_key: u64,
    /// Declarations of S': carried, to check, and of those new (no
    /// declaration of S declares their first name first).
    pub decls_new: u64,
    pub to_check: u64,
    pub fresh: u64,
    /// Reads written for the carried declarations: the listed ones,
    /// renumbered (the closure is not written: the reader of a sample
    /// derives it, [`Allow`]).
    pub listed_reads: u64,
    /// The static layer was not used: PRODUCER lists this built-in, which
    /// the static key does not know (section 7.2).
    pub static_refused: Option<crate::kompot::Name>,
    /// Wall time of the steps: SHA-256 of both files, parts of both,
    /// names of both files' records (computed at the same time as the
    /// parts: the two overlap), static keys of both, the rest (closures
    /// included).
    pub hash: Duration,
    pub parts: Duration,
    pub named: Duration,
    pub keys: Duration,
    pub rest: Duration,
}

#[derive(Debug)]
pub enum Error {
    /// K is not bound to S.
    Kompot(kompot::Error),
    /// S (0) or S' (1) is malformed or declined.
    Susz(u8, digest::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Kompot(e) => write!(f, "K: {e}"),
            Error::Susz(0, e) => write!(f, "S: {e}"),
            Error::Susz(_, e) => write!(f, "S': {e}"),
        }
    }
}

impl std::error::Error for Error {}

/// Carries K, bound to `s`, to `s2` (section 7). Both files are read with
/// every check a reader makes without types (structure, and rule P in
/// proof blocks): a file with any failure is refused. Returns K' and a
/// summary. A carried trace keeps its listed reads only: the trap's
/// allow-list of a sampled declaration is derived from S' by [`Allow`].
pub fn carry(s: &[u8], k: &Kompot, s2: &[u8], threads: usize) -> Result<(Kompot, Summary), Error> {
    carry_opts(
        s,
        k,
        s2,
        &Options {
            threads,
            ..Options::default()
        },
    )
}

/// How [`carry_opts`] carries.
#[derive(Debug, Clone)]
pub struct Options {
    pub threads: usize,
    /// Use the trace layer (off: the static key alone, to test it).
    pub traces: bool,
    /// The SHA-256 of S and of S', when the caller took them already (a
    /// [`crate::kompot::Pin`] of each, taken before the files were mapped;
    /// the caller verifies the pins after the carry). `None`: hashed here.
    pub hashes: Option<(crate::kompot::Hash, crate::kompot::Hash)>,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            threads: 1,
            traces: true,
            hashes: None,
        }
    }
}

/// [`carry`] with [`Options`].
pub fn carry_opts(
    s: &[u8],
    k: &Kompot,
    s2: &[u8],
    o: &Options,
) -> Result<(Kompot, Summary), Error> {
    let threads = o.threads.max(1);
    let traces = &k.traces;
    let mut sum = Summary::default();
    let t = Instant::now();
    let (h, h2) = match o.hashes {
        Some(x) => x,
        None => std::thread::scope(|sc| {
            let a = sc.spawn(|| kompot::sha256(s));
            (a.join().unwrap(), kompot::sha256(s2))
        }),
    };
    sum.hash = t.elapsed();
    k.check_sha256(&h).map_err(Error::Kompot)?;
    // Both files at once, and of each its parts and the names of its
    // records at once: each of the four reads MAIN in one thread, so they
    // overlap (the names only for files read by the same rules, known
    // from their sections). Failures are reported in the order they were
    // when the four ran one after another: S's parts, S''s, the counts,
    // then the names.
    let fl = |b: &[u8]| read::File::open(b).ok().map(|f| parts::flavour(&f));
    let named_too = matches!((fl(s), fl(s2)), (Some(a), Some(b)) if a == b);
    let timed = |f: &dyn Fn() -> Result<Named, digest::Error>| {
        let t = Instant::now();
        (f(), t.elapsed())
    };
    let ((p, tp), (p2, tp2), named_both) = std::thread::scope(|sc| {
        let a = sc.spawn(|| {
            let t = Instant::now();
            (parts::parts(s, threads), t.elapsed())
        });
        let b = sc.spawn(|| {
            let t = Instant::now();
            (parts::parts(s2, threads), t.elapsed())
        });
        let named = named_too.then(|| {
            let c = sc.spawn(|| timed(&|| parts::named(s, threads)));
            let d = timed(&|| parts::named(s2, threads));
            (c.join().unwrap(), d)
        });
        (a.join().unwrap(), b.join().unwrap(), named)
    });
    sum.parts = tp.max(tp2);
    let p = p.map_err(|e| Error::Susz(0, e))?;
    let p2 = p2.map_err(|e| Error::Susz(1, e))?;
    k.check_counts(&counts(&p)).map_err(Error::Kompot)?;
    let same_flavour = p.flavour == p2.flavour;
    // the static layer only for a producer whose built-ins the key knows
    // (section 7.2)
    sum.static_refused = statickey::unknown_builtin(&k.producer.builtins).cloned();
    let static_ok = sum.static_refused.is_none();
    let (named, named2) = match (same_flavour, named_both) {
        (true, Some(((a, ta), (b, tb)))) => {
            sum.named = ta.max(tb);
            (
                a.map_err(|e| Error::Susz(0, e))?,
                b.map_err(|e| Error::Susz(1, e))?,
            )
        }
        _ => (Named::default(), Named::default()),
    };
    let t = Instant::now();
    let (keys, keys2) = if same_flavour {
        std::thread::scope(|sc| {
            let a = sc.spawn(|| statickey::keys_threads(&p, &named, threads));
            (
                a.join().unwrap(),
                statickey::keys_threads(&p2, &named2, threads),
            )
        })
    } else {
        (Keys::default(), Keys::default())
    };
    sum.keys = t.elapsed();
    let t = Instant::now();
    let nd = p.decls();
    // per declaration of S: the declaration of S' with the same first
    // name and an equal sig (a block's sig covers all its members), or NONE
    // (lookups by name in a sorted table: one per declaration, in
    // parallel, as is `d2_of`)
    let sig2: Vec<u32> = parts::par_map(threads, nd, |y| {
        let a = &p.consts[p.decl_consts(y as u32).start as usize];
        match p2.lookup(&a.name) {
            Some(c2) if p2.consts[c2 as usize].sig == a.sig => p2.decl_of(c2),
            Some(_) => SIG_CHANGED,
            None => NONE,
        }
    });
    let builtins: Vec<Option<u32>> = k
        .producer
        .builtins
        .iter()
        .map(|n| p2.lookup(&parts::name_hash(n)))
        .collect();
    // implicit built-ins (section 3.1): the declaring declaration in S and
    // in S' of each name of the list
    let implicit: Vec<(u32, u32)> = if k.producer.implicit_builtins {
        kompot::IMPLICIT_BUILTINS
            .iter()
            .map(|n| {
                let h = parts::name_hash(&kompot::name(n));
                (
                    p.lookup(&h).map_or(NONE, |c| p.decl_of(c)),
                    p2.lookup(&h).map_or(NONE, |c| p2.decl_of(c)),
                )
            })
            .collect()
    } else {
        Vec::new()
    };

    let n2 = p2.decls();
    // the declaration of S' whose first name is D's
    let d2_of: Vec<Option<u32>> = parts::par_map(threads, nd, |d| {
        let first = p.decl_consts(d as u32).start;
        p2.lookup(&p.consts[first as usize].name)
            .filter(|&c| p2.decl_consts(p2.decl_of(c)).start == c)
            .map(|c| p2.decl_of(c))
    });
    let cx = Cx {
        k,
        p: &p,
        p2: &p2,
        named: &named,
        sig2: &sig2,
        builtins: &builtins,
        implicit: &implicit,
        same_flavour,
        static_ok,
        traces_on: o.traces,
        keys: &keys,
        keys2: &keys2,
    };
    // in parallel, by chunks of declarations: (d, verdict, K' trace)
    let next = AtomicUsize::new(0);
    // small chunks: a declaration's closure may be far larger than most
    // (no verdict depends on which thread computes it)
    const CHUNK: usize = 64;
    let results: Vec<Vec<(u32, Verdict)>> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads.min(nd.div_ceil(CHUNK)).max(1))
            .map(|_| {
                sc.spawn(|| {
                    let mut w = Walk {
                        stamp: vec![0; nd],
                        gen: 0,
                        stack: Vec::new(),
                        members: Vec::new(),
                    };
                    let mut out = Vec::new();
                    loop {
                        let lo = next.fetch_add(CHUNK, Ordering::Relaxed);
                        if lo >= nd {
                            return out;
                        }
                        for d in lo..(lo + CHUNK).min(nd) {
                            let d = d as u32;
                            let d2 = d2_of[d as usize];
                            let tr = if cx.traces_on {
                                cx.one(d, d2, &traces[d as usize], &mut w)
                            } else {
                                Err(Reason::Untraced)
                            };
                            let by_key = cx.by_key(d, d2);
                            out.push((d, Verdict { trace: tr, by_key }));
                        }
                    }
                })
            })
            .collect();
        hs.into_iter()
            .map(|h| h.join().expect("a carry worker panicked"))
            .collect()
    });
    let mut outcomes = vec![Outcome::ToCheck; n2];
    let mut traces2 = vec![Trace::default(); n2];
    let mut has_pred = vec![false; n2];
    sum.decls = nd as u64;
    for d2 in d2_of.iter().flatten() {
        has_pred[*d2 as usize] = true;
    }
    for (d, v) in results.into_iter().flatten() {
        if v.by_key {
            sum.static_alone += 1;
        }
        if same_flavour
            && statickey::keyed_kind(named.kinds[d as usize])
            && keys.key[d as usize].is_none()
        {
            sum.no_key += 1;
        }
        match v.trace {
            Err(r) => {
                sum.by_reason[r.index()] += 1;
                if v.by_key {
                    // the floor: carried by the static key, no trace (the
                    // trap of a sample derives its Merkle closure, [`Allow`])
                    let d2 = d2_of[d as usize].unwrap();
                    sum.carried += 1;
                    sum.carried_static += 1;
                    outcomes[d2 as usize] = Outcome::Carried;
                    traces2[d2 as usize] = Trace {
                        untraced: true,
                        ..Trace::default()
                    };
                }
            }
            Ok(t2) => {
                let d2 = d2_of[d as usize].unwrap();
                sum.carried += 1;
                sum.carried_trace += 1;
                sum.listed_reads += t2.reads.len() as u64;
                outcomes[d2 as usize] = Outcome::Carried;
                traces2[d2 as usize] = t2;
            }
        }
    }
    sum.decls_new = n2 as u64;
    sum.to_check = n2 as u64 - sum.carried;
    sum.fresh = has_pred.iter().filter(|x| !**x).count() as u64;
    let out = Kompot {
        binding: Binding {
            susz_sha256: h2,
            carried_from: h,
        },
        producer: k.producer.clone(),
        counts: counts(&p2),
        outcomes,
        traces: traces2,
    };
    sum.rest = t.elapsed();
    Ok((out, sum))
}

const NONE: u32 = u32::MAX;
/// `sig2`: S' declares the name, with another sig.
const SIG_CHANGED: u32 = u32::MAX - 1;

fn counts(p: &Parts) -> Counts {
    Counts {
        consts: p.consts.len() as u32,
        decls: p.decls() as u32,
        names: p.names,
    }
}

/// A worker's closure walk: a stamp per declaration of S.
struct Walk {
    stamp: Vec<u32>,
    gen: u32,
    stack: Vec<u32>,
    members: Vec<u32>,
}

/// A declaration's verdict by each layer: its trace (K' trace, or why
/// not), and whether its static key carries it.
struct Verdict {
    trace: Result<Trace, Reason>,
    by_key: bool,
}

/// What every declaration's verdict needs.
struct Cx<'a> {
    k: &'a Kompot,
    p: &'a Parts,
    p2: &'a Parts,
    named: &'a Named,
    sig2: &'a [u32],
    builtins: &'a [Option<u32>],
    implicit: &'a [(u32, u32)],
    same_flavour: bool,
    static_ok: bool,
    traces_on: bool,
    keys: &'a Keys,
    keys2: &'a Keys,
}

impl Cx<'_> {
    /// Whether declaration `d` of S carries to `d2` by its static key
    /// (section 7.1, the second layer): accepted, a definition, theorem or
    /// opaque, both files read by the same rules, and a key in each file,
    /// equal. The key covers its own parts, so its names and their order.
    fn by_key(&self, d: u32, d2: Option<u32>) -> bool {
        let Some(d2) = d2 else { return false };
        self.same_flavour
            && self.static_ok
            && self.k.outcomes[d as usize].is_accepted()
            // a check its producer marked recheck (Pestka: a derivation
            // that swallowed a failure) is not one a trap can audit
            && !self.k.traces[d as usize].recheck
            && statickey::keyed_kind(self.named.kinds[d as usize])
            && self.keys.key[d as usize].is_some()
            && self.keys.key[d as usize] == self.keys2.key[d2 as usize]
    }

    /// Declaration `d` of S carried to `d2`: its trace in K', or why not
    /// (the first reason, in the order of section 7.1's conditions).
    fn one(&self, d: u32, d2: Option<u32>, t: &Trace, w: &mut Walk) -> Result<Trace, Reason> {
        let (p, p2) = (self.p, self.p2);
        if !self.same_flavour {
            return Err(Reason::Flavour);
        }
        if !self.k.outcomes[d as usize].is_accepted() {
            return Err(Reason::Outcome);
        }
        if t.uncarryable {
            return Err(Reason::Uncarryable);
        }
        if t.recheck {
            return Err(Reason::Recheck);
        }
        if t.untraced {
            return Err(Reason::Untraced);
        }
        let Some(d2) = d2 else {
            return Err(Reason::Gone);
        };
        // condition 3: the same names in the same order, every part equal
        // (its own hints too: an unsafe or partial definition may unfold
        // itself)
        let (own, own2) = (p.decl_consts(d), p2.decl_consts(d2));
        if own.len() != own2.len()
            || own
                .clone()
                .zip(own2)
                .any(|(a, b)| p.consts[a as usize] != p2.consts[b as usize])
        {
            return Err(Reason::OwnChanged);
        }
        // condition 4: the closure C(D), failing closed on any name S does
        // not declare before D
        w.gen = w.gen.wrapping_add(1);
        if w.gen == 0 {
            w.stamp.iter_mut().for_each(|x| *x = 0);
            w.gen = 1;
        }
        let gen = w.gen;
        w.stamp[d as usize] = gen; // own: never a read
        w.stack.clear();
        w.members.clear();
        let Walk {
            stamp,
            stack,
            members,
            ..
        } = w;
        let mut add = |y: u32, stack: &mut Vec<u32>, members: &mut Vec<u32>| -> bool {
            if y == d {
                return true;
            }
            if y > d {
                // UNDECLARED is above every declaration
                return false;
            }
            let s = &mut stamp[y as usize];
            if *s != gen {
                *s = gen;
                stack.push(y);
                members.push(y);
            }
            true
        };
        let n = self.named;
        for &y in n.sig.get(d).iter().chain(n.val.get(d)) {
            if !add(y, stack, members) {
                return Err(Reason::Undeclared);
            }
        }
        for &x in &t.reads {
            let y = p.decl_of((x >> 2) as u32);
            if !add(y, stack, members) {
                return Err(Reason::Undeclared);
            }
            if x & 3 == Part::Value as u64 && y != d {
                for &z in n.val.get(y) {
                    if !add(z, stack, members) {
                        return Err(Reason::Undeclared);
                    }
                }
            }
        }
        for &(e, _) in self.implicit {
            if e < d {
                add(e, stack, members);
            }
        }
        while let Some(y) = stack.pop() {
            for &z in n.sig.get(y) {
                if !add(z, stack, members) {
                    return Err(Reason::Undeclared);
                }
            }
        }
        // condition 6: absent built-ins, listed and implicit
        if t.absent
            .iter()
            .any(|&i| self.builtins[i as usize].is_some_and(|c| p2.decl_of(c) < d2))
        {
            return Err(Reason::AbsentPresent);
        }
        if self
            .implicit
            .iter()
            .any(|&(e, e2)| (e == NONE || e > d) && e2 < d2)
        {
            return Err(Reason::AbsentPresent);
        }
        // condition 5, listed reads: a value read is a read of the sig too
        let mut changed: Option<Part> = None;
        let mut reads: Vec<u64> = Vec::with_capacity(t.reads.len());
        for &x in &t.reads {
            let c = (x >> 2) as u32;
            let a = &p.consts[c as usize];
            let Some(c2) = p2.lookup(&a.name).filter(|&c2| p2.decl_of(c2) <= d2) else {
                return Err(Reason::ReadMissing);
            };
            if own.contains(&c) {
                // own parts were compared whole; a read of them is kept
                reads.push((c2 as u64) << 2 | (x & 3));
                continue;
            }
            if p2.decl_of(c2) == d2 {
                return Err(Reason::ReadMissing);
            }
            let b = &p2.consts[c2 as usize];
            let part = Part::from_bits(x).expect("the reader checked the part");
            let diff = match part {
                Part::Sig => (a.sig != b.sig).then_some(Part::Sig),
                // every read implies a read of the sig
                Part::Value | Part::Hints if a.sig != b.sig => Some(Part::Sig),
                Part::Value => (a.value != b.value).then_some(Part::Value),
                Part::Hints => (a.hints != b.hints).then_some(Part::Hints),
            };
            if changed.is_none() {
                changed = diff;
            }
            reads.push((c2 as u64) << 2 | (x & 3));
        }
        if let Some(part) = changed {
            return Err(Reason::ReadChanged(part));
        }
        // condition 5, the closure's sigs (not written into K': the reader
        // of a sample derives the closure, [`Allow`])
        for &y in members.iter() {
            match self.sig2[y as usize] {
                NONE => return Err(Reason::NamedMissing),
                SIG_CHANGED => return Err(Reason::NamedChanged),
                y2 if y2 >= d2 => return Err(Reason::NamedMissing),
                _ => {}
            }
        }
        // sorted as a reader gives them back
        reads.sort_unstable();
        reads.dedup();
        Ok(Trace {
            uncarryable: false,
            recheck: false,
            untraced: false,
            reads,
            absent: t.absent.clone(),
        })
    }
}

/// The trap's allow-list of a carried declaration of S' (sections 7.1 and
/// 7.3), derived by the reader of a sample from S' and K' alone: `carry`
/// writes a carried trace's listed reads only, and no reads for a
/// declaration carried by its static key. Built once per check with K'
/// (S''s parts and the names of its records), and only when the sample is
/// not empty.
pub struct Allow {
    p2: Parts,
    named2: Named,
    implied: statickey::Implied,
    /// The declarations of S' that declare a name of section 3.1's list,
    /// when PRODUCER has implicit built-ins.
    implicit: Vec<u32>,
}

/// A walk's marks per declaration of S', reused across declarations.
#[derive(Default)]
struct Marks {
    sig: Vec<u32>,
    full: Vec<u32>,
    gen: u32,
    stack: Vec<(u32, bool)>,
}

impl Marks {
    /// A new generation over `n` declarations.
    fn next(&mut self, n: usize) -> u32 {
        if self.sig.len() != n {
            self.sig = vec![0; n];
            self.full = vec![0; n];
            self.gen = 0;
        }
        self.gen = self.gen.wrapping_add(1);
        if self.gen == 0 {
            self.sig.iter_mut().for_each(|x| *x = 0);
            self.full.iter_mut().for_each(|x| *x = 0);
            self.gen = 1;
        }
        self.stack.clear();
        self.gen
    }
}

impl Allow {
    /// For the Susz file `s2` that K' is bound to, read with the checks of
    /// [`parts::parts`] and [`parts::named`], with `producer`, K''s.
    pub fn new(
        s2: &[u8],
        producer: &kompot::Producer,
        threads: usize,
    ) -> Result<Allow, digest::Error> {
        let threads = threads.max(1);
        let (p2, named2) = std::thread::scope(|sc| {
            let a = sc.spawn(|| parts::parts(s2, threads));
            (a.join().unwrap(), parts::named(s2, threads))
        });
        Ok(Allow::of(p2?, named2?, producer, threads))
    }

    fn of(p2: Parts, named2: Named, producer: &kompot::Producer, threads: usize) -> Allow {
        let implied = statickey::implied(&p2, &named2, threads);
        let implicit = if producer.implicit_builtins {
            kompot::IMPLICIT_BUILTINS
                .iter()
                .filter_map(|n| p2.lookup(&parts::name_hash(&kompot::name(n))))
                .map(|c| p2.decl_of(c))
                .collect()
        } else {
            Vec::new()
        };
        Allow {
            p2,
            named2,
            implied,
            implicit,
        }
    }

    /// Declarations of S'.
    pub fn decls(&self) -> usize {
        self.p2.decls()
    }

    /// The allow-list of declaration `d2` of S', whose record in K' is
    /// `t`: read entries, sorted, without duplicates. Carried by its trace:
    /// the listed reads and the closure C(D) of section 6.1, a `sig` read
    /// of the first constant of every declaration of S' that declares a
    /// name of it, but `d2` itself. Carried by its static key (untraced):
    /// its Merkle closure ([`Allow::key_closure`]). A name not declared
    /// before `d2` is left out (it makes nothing visible).
    pub fn reads(&self, d2: u32, t: &Trace) -> Vec<u64> {
        self.reads_with(d2, t, &mut Marks::default())
    }

    /// [`Allow::reads`] of each of `ds`, with `trace(d2)` its record in K',
    /// on `threads` threads.
    pub fn reads_all<'t>(
        &self,
        ds: &[u32],
        trace: impl Fn(u32) -> &'t Trace + Sync,
        threads: usize,
    ) -> Vec<Vec<u64>> {
        let next = AtomicUsize::new(0);
        const CHUNK: usize = 16;
        let mut parts: Vec<Vec<(usize, Vec<u64>)>> = std::thread::scope(|sc| {
            let hs: Vec<_> = (0..threads.clamp(1, ds.len().div_ceil(CHUNK).max(1)))
                .map(|_| {
                    sc.spawn(|| {
                        let mut m = Marks::default();
                        let mut out = Vec::new();
                        loop {
                            let lo = next.fetch_add(CHUNK, Ordering::Relaxed);
                            if lo >= ds.len() {
                                return out;
                            }
                            for i in lo..(lo + CHUNK).min(ds.len()) {
                                out.push((i, self.reads_with(ds[i], trace(ds[i]), &mut m)));
                            }
                        }
                    })
                })
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let mut all = vec![Vec::new(); ds.len()];
        for (i, r) in parts.iter_mut().flat_map(|p| p.drain(..)) {
            all[i] = r;
        }
        all
    }

    fn reads_with(&self, d2: u32, t: &Trace, m: &mut Marks) -> Vec<u64> {
        if t.untraced {
            self.key_closure(d2, m)
        } else {
            self.closure(d2, t, m)
        }
    }

    /// C(D) of section 6.1 in S', with the listed reads.
    fn closure(&self, d2: u32, t: &Trace, m: &mut Marks) -> Vec<u64> {
        let (p2, n2) = (&self.p2, &self.named2);
        let n = p2.decls();
        let gen = m.next(n);
        let mut reads: Vec<u64> = t.reads.clone();
        let Marks { sig: stamp, stack, .. } = m;
        let mut members: Vec<u32> = Vec::new();
        let mut add = |y: u32, stack: &mut Vec<(u32, bool)>, members: &mut Vec<u32>| {
            // own names are never a read; a name declared at or after d2
            // (UNDECLARED included) makes nothing visible
            if y >= d2 {
                return;
            }
            let s = &mut stamp[y as usize];
            if *s != gen {
                *s = gen;
                stack.push((y, false));
                members.push(y);
            }
        };
        for &y in n2.sig.get(d2).iter().chain(n2.val.get(d2)) {
            add(y, stack, &mut members);
        }
        for &x in &t.reads {
            let c = (x >> 2) as u32;
            if c as usize >= p2.consts.len() {
                continue;
            }
            let y = p2.decl_of(c);
            add(y, stack, &mut members);
            if x & 3 == Part::Value as u64 && y != d2 {
                for &z in n2.val.get(y) {
                    add(z, stack, &mut members);
                }
            }
        }
        for &e in &self.implicit {
            add(e, stack, &mut members);
        }
        while let Some((y, _)) = stack.pop() {
            for &z in n2.sig.get(y) {
                add(z, stack, &mut members);
            }
        }
        for y in members {
            reads.push(Trace::read(p2.decl_consts(y).start, Part::Sig));
        }
        reads.sort_unstable();
        reads.dedup();
        reads
    }

    /// The Merkle closure of declaration `d2` of S' as read entries
    /// (section 7.1): what its key hashes, made visible to the trap. Every
    /// declaration the key reaches, but `d2`, by a `sig` read of its first
    /// constant (the whole declaration visible); of `d2` and of every
    /// declaration reached by its key (not an opaque's sig key), the
    /// `value` and `hints` of each constant (empty for an axiom or an
    /// inductive, whose key covers them all the same; a kernel may open
    /// them). Reached: the names of the records (of the sig names only
    /// for a sig key) and the declarations of the implied names.
    fn key_closure(&self, d2: u32, w: &mut Marks) -> Vec<u64> {
        let (p2, n2, k2) = (&self.p2, &self.named2, &self.implied);
        let n = p2.decls();
        let gen = w.next(n);
        let mut reads = Vec::new();
        w.stack.push((d2, true));
        while let Some((y, full)) = w.stack.pop() {
            let yu = y as usize;
            let seen = w.sig[yu] == gen || w.full[yu] == gen;
            if full {
                if w.full[yu] == gen {
                    continue;
                }
                w.full[yu] = gen;
            } else {
                if seen {
                    continue;
                }
                w.sig[yu] = gen;
            }
            let cs = p2.decl_consts(y);
            if y != d2 && !seen {
                reads.push(Trace::read(cs.start, Part::Sig));
            }
            if full {
                for c in cs {
                    reads.push(Trace::read(c, Part::Value));
                    reads.push(Trace::read(c, Part::Hints));
                }
            }
            let (names, set): (&[&[u32]], u32) = if full {
                (&[n2.sig.get(y), n2.val.get(y)], k2.implied[yu])
            } else {
                (&[n2.sig.get(y)], k2.implied_sig[yu])
            };
            for l in names {
                for &z in *l {
                    // a key exists: every name is declared, before y
                    if z != y && (z as usize) < n {
                        w.stack
                            .push((z, !statickey::sig_only(n2.kinds[z as usize])));
                    }
                }
            }
            for (i, &e) in k2.implied_decl.iter().enumerate() {
                if set >> i & 1 != 0 && e != y && (e as usize) < n {
                    w.stack
                        .push((e, !statickey::sig_only(n2.kinds[e as usize])));
                }
            }
        }
        reads.sort_unstable();
        reads.dedup();
        reads
    }
}
