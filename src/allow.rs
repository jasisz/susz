//! The trap's allow-lists (Kompot section 7.1), derived by the reader of
//! the sample: of a declaration carried by its trace, its listed reads and
//! the closure C(D) of section 6.1; of one carried by its static key, its
//! Merkle closure. K' holds neither closure.
//!
//! Lazy: only the declarations the sample reaches are walked, each once,
//! by a [`Source`] of the names of their records. A kernel that holds the
//! file's terms already gives its own source; [`FileSource`] reads MAIN.

use crate::kompot::{self, Part, Trace};
use crate::parts::{self, BuildFx, Terms, UNDECLARED};
use crate::statickey::{self, Named3};
use std::collections::{HashMap, HashSet};
use std::ops::Range;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, RwLock};

/// The names of the records of S''s declarations, one declaration at a
/// time.
pub trait Source: Sync {
    /// Declarations of S'.
    fn decls(&self) -> usize;
    /// Constants of S'.
    fn consts(&self) -> u32;
    /// The constants declaration `d` declares.
    fn decl_consts(&self, d: u32) -> Range<u32>;
    /// The declaration declaring constant `c` (below [`Source::consts`]).
    fn decl_of(&self, c: u32) -> u32;
    /// Whether declaration `d` is an opaque (kind 3, a sig key when named,
    /// [`statickey::sig_only`]) or a Quot declaration (kind 4, a trigger).
    /// Other kinds may be given as any other byte.
    fn kind(&self, d: u32) -> u8;
    /// The declaration declaring the name of these string components, if
    /// one does.
    fn declaring(&self, name: &[&str]) -> Option<u32>;
    /// The declarations that declaration `d`'s records name, into `out`,
    /// sorted, without duplicates, [`UNDECLARED`] for a name no
    /// declaration declares; of its sig (`value` false: its constants'
    /// types, an inductive's rules and name fields) or of its value (a
    /// definition's, theorem's or opaque's value, or proof block). Returns
    /// the literal bits of those records ([`parts::LIT_NAT_SIG`],
    /// [`parts::LIT_STR_SIG`], [`parts::LIT_BYTE_ARRAY_SIG`], unshifted).
    /// [`parts::Terms::walk`] is the reference.
    fn names(&self, d: u32, value: bool, out: &mut Vec<u32>) -> Result<u8, String>;
}

/// [`Source`] of a Susz file: MAIN read once, without hashing
/// ([`parts::Terms`]); the records of a declaration walked when asked.
pub struct FileSource<'b> {
    t: Terms<'b>,
}

impl<'b> FileSource<'b> {
    pub fn new(bytes: &'b [u8]) -> Result<FileSource<'b>, crate::digest::Error> {
        Ok(FileSource {
            t: Terms::read(bytes)?,
        })
    }
    pub fn terms(&self) -> &Terms<'b> {
        &self.t
    }
}

impl Source for FileSource<'_> {
    fn decls(&self) -> usize {
        self.t.decls()
    }
    fn consts(&self) -> u32 {
        *self.t.consts.last().unwrap()
    }
    fn decl_consts(&self, d: u32) -> Range<u32> {
        self.t.consts[d as usize]..self.t.consts[d as usize + 1]
    }
    fn decl_of(&self, c: u32) -> u32 {
        (self.t.consts.partition_point(|&s| s <= c) - 1) as u32
    }
    fn kind(&self, d: u32) -> u8 {
        self.t.kinds[d as usize]
    }
    fn declaring(&self, name: &[&str]) -> Option<u32> {
        parts::declaring(self.t.bytes(), self.t.state(), name)
    }
    fn names(&self, d: u32, value: bool, out: &mut Vec<u32>) -> Result<u8, String> {
        let mut seen: HashSet<u32, BuildFx> = HashSet::default();
        let mut stack = Vec::new();
        self.t
            .walk(d, value, &mut seen, &mut stack, out)
            .map_err(|e| e.to_string())
    }
}

/// One declaration's names, of its sig or value, and their literal bits.
type Names = Arc<(Box<[u32]>, u8)>;

const SHARDS: usize = 64;

/// One shard of the names asked so far, by (declaration, value).
type Shard = RwLock<HashMap<(u32, bool), Names, BuildFx>>;

/// The allow-lists of the sample, from a [`Source`]. Names are asked of
/// the source once per declaration and part (sig, value), when a walk
/// first reaches them.
pub struct Allow<'s> {
    src: &'s dyn Source,
    memo: Vec<Shard>,
    walked: AtomicUsize,
    error: Mutex<Option<String>>,
    /// The declarations of S' that declare a name of section 3.1's list,
    /// when PRODUCER has implicit built-ins.
    implicit: Vec<u32>,
    /// The declarations of [`statickey::IMPLIED`] (UNDECLARED: none).
    implied_decl: Vec<u32>,
    /// The declarations of the triggers' names, sorted: Nat operations,
    /// Nat decisions, Nat constructors, String constructors.
    triggers: [Vec<u32>; 4],
}

impl<'s> Allow<'s> {
    /// For S' given by `src`, with `producer`, K''s.
    pub fn new(src: &'s dyn Source, producer: &kompot::Producer) -> Allow<'s> {
        let implicit = if producer.implicit_builtins {
            kompot::IMPLICIT_BUILTINS
                .iter()
                .filter_map(|n| src.declaring(n))
                .collect()
        } else {
            Vec::new()
        };
        let implied_decl = statickey::IMPLIED
            .iter()
            .map(|n| src.declaring(n).unwrap_or(UNDECLARED))
            .collect();
        let decls_of = |names: &[Vec<&str>]| {
            let mut v: Vec<u32> = names.iter().filter_map(|n| src.declaring(n)).collect();
            v.sort_unstable();
            v
        };
        let nat = |ops: &[&'static str]| -> Vec<Vec<&'static str>> {
            ops.iter().map(|op| vec!["Nat", op]).collect()
        };
        let triggers = [
            decls_of(&nat(statickey::NAT_OPS)),
            decls_of(&nat(statickey::NAT_DECISIONS)),
            decls_of(&nat(statickey::NAT_CTORS)),
            decls_of(
                &statickey::STR_CTORS
                    .iter()
                    .map(|n| n.to_vec())
                    .collect::<Vec<_>>(),
            ),
        ];
        Allow {
            src,
            memo: (0..SHARDS)
                .map(|_| RwLock::new(HashMap::default()))
                .collect(),
            walked: AtomicUsize::new(0),
            error: Mutex::new(None),
            implicit,
            implied_decl,
            triggers,
        }
    }

    /// Declarations of S'.
    pub fn decls(&self) -> usize {
        self.src.decls()
    }

    /// Declarations whose names were asked of the source so far, sig and
    /// value counted apart.
    pub fn walked(&self) -> usize {
        self.walked.load(Ordering::Relaxed)
    }

    /// The names of `d`'s sig or value, asked of the source once.
    fn names(&self, d: u32, value: bool) -> Names {
        let shard = &self.memo[d as usize % SHARDS];
        if let Some(n) = shard.read().unwrap().get(&(d, value)) {
            return n.clone();
        }
        let mut out = Vec::new();
        let lit = match self.src.names(d, value, &mut out) {
            Ok(l) => l,
            Err(e) => {
                self.error.lock().unwrap().get_or_insert(e);
                out.clear();
                0
            }
        };
        let n: Names = Arc::new((out.into_boxed_slice(), lit));
        let mut w = shard.write().unwrap();
        let e = w.entry((d, value)).or_insert_with(|| {
            self.walked.fetch_add(1, Ordering::Relaxed);
            n
        });
        e.clone()
    }

    /// The allow-list of declaration `d2` of S', whose record in K' is
    /// `t`: read entries, sorted, without duplicates. Carried by its trace:
    /// the listed reads and the closure C(D) of section 6.1, a `sig` read
    /// of the first constant of every declaration of S' that declares a
    /// name of it, but `d2` itself. Carried by its static key (untraced):
    /// its Merkle closure ([`Allow::key_closure`]). A name not declared
    /// before `d2` is left out (it makes nothing visible). An error of the
    /// source fails the whole derivation ([`Allow::reads_all`]).
    pub fn reads(&self, d2: u32, t: &Trace) -> Result<Vec<u64>, String> {
        let r = self.reads_one(d2, t);
        match self.error.lock().unwrap().clone() {
            Some(e) => Err(e),
            None => Ok(r),
        }
    }

    /// [`Allow::reads`] of each of `ds`, with `trace(d2)` its record in K',
    /// on `threads` threads.
    pub fn reads_all<'t>(
        &self,
        ds: &[u32],
        trace: impl Fn(u32) -> &'t Trace + Sync,
        threads: usize,
    ) -> Result<Vec<Vec<u64>>, String> {
        let next = AtomicUsize::new(0);
        const CHUNK: usize = 16;
        let mut parts: Vec<Vec<(usize, Vec<u64>)>> = std::thread::scope(|sc| {
            let hs: Vec<_> = (0..threads.clamp(1, ds.len().div_ceil(CHUNK).max(1)))
                .map(|_| {
                    sc.spawn(|| {
                        let mut out = Vec::new();
                        loop {
                            let lo = next.fetch_add(CHUNK, Ordering::Relaxed);
                            if lo >= ds.len() {
                                return out;
                            }
                            let hi = (lo + CHUNK).min(ds.len());
                            for (i, &d) in ds[lo..hi].iter().enumerate() {
                                out.push((lo + i, self.reads_one(d, trace(d))));
                            }
                        }
                    })
                })
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        if let Some(e) = self.error.lock().unwrap().clone() {
            return Err(e);
        }
        let mut all = vec![Vec::new(); ds.len()];
        for (i, r) in parts.iter_mut().flat_map(|p| p.drain(..)) {
            all[i] = r;
        }
        Ok(all)
    }

    fn reads_one(&self, d2: u32, t: &Trace) -> Vec<u64> {
        if t.untraced {
            self.key_closure(d2)
        } else {
            self.closure(d2, t)
        }
    }

    /// C(D) of section 6.1 in S', with the listed reads.
    fn closure(&self, d2: u32, t: &Trace) -> Vec<u64> {
        let src = self.src;
        let mut reads: Vec<u64> = t.reads.clone();
        let mut seen: HashSet<u32, BuildFx> = HashSet::default();
        let mut stack: Vec<u32> = Vec::new();
        let mut add = |y: u32, stack: &mut Vec<u32>| {
            // own names are never a read; a name declared at or after d2
            // (UNDECLARED included) makes nothing visible
            if y < d2 && seen.insert(y) {
                stack.push(y);
                reads.push(Trace::read(src.decl_consts(y).start, Part::Sig));
            }
        };
        for value in [false, true] {
            for &y in self.names(d2, value).0.iter() {
                add(y, &mut stack);
            }
        }
        for &x in &t.reads {
            let c = (x >> 2) as u32;
            if c >= src.consts() {
                continue;
            }
            let y = src.decl_of(c);
            add(y, &mut stack);
            if x & 3 == Part::Value as u64 && y != d2 {
                for &z in self.names(y, true).0.iter() {
                    add(z, &mut stack);
                }
            }
        }
        for &e in &self.implicit {
            add(e, &mut stack);
        }
        while let Some(y) = stack.pop() {
            for &z in self.names(y, false).0.iter() {
                add(z, &mut stack);
            }
        }
        reads.sort_unstable();
        reads.dedup();
        reads
    }

    /// The implied names of declaration `y` ([`statickey::implied_set`]):
    /// of its sig and value (`full`) or of its sig only.
    fn implied(&self, y: u32, full: bool) -> u32 {
        let (sig, ls) = &*self.names(y, false);
        let any =
            |l: &[u32], t: &[u32]| !t.is_empty() && l.iter().any(|x| t.binary_search(x).is_ok());
        let of = |l: &[u32]| Named3 {
            nat_op: any(l, &self.triggers[0]),
            nat_dec: any(l, &self.triggers[1]),
            nat_ctor: any(l, &self.triggers[2]),
            str_ctor: any(l, &self.triggers[3]),
        };
        let kind = self.src.kind(y);
        if !full {
            return statickey::implied_set(*ls, of(sig), kind, false);
        }
        let (val, lv) = &*self.names(y, true);
        let (ns, nv) = (of(sig), of(val));
        let both = Named3 {
            nat_op: ns.nat_op || nv.nat_op,
            nat_dec: ns.nat_dec || nv.nat_dec,
            nat_ctor: ns.nat_ctor || nv.nat_ctor,
            str_ctor: ns.str_ctor || nv.str_ctor,
        };
        statickey::implied_set(*ls | *lv << 2, both, kind, true)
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
    fn key_closure(&self, d2: u32) -> Vec<u64> {
        let src = self.src;
        let n = src.decls();
        // per declaration reached: bit 0 sig, bit 1 full
        let mut marks: HashMap<u32, u8, BuildFx> = HashMap::default();
        let mut stack: Vec<(u32, bool)> = vec![(d2, true)];
        let mut reads = Vec::new();
        while let Some((y, full)) = stack.pop() {
            let m = marks.entry(y).or_insert(0);
            let seen = *m != 0;
            if full {
                if *m & 2 != 0 {
                    continue;
                }
                *m |= 2;
            } else {
                if seen {
                    continue;
                }
                *m |= 1;
            }
            let cs = src.decl_consts(y);
            if y != d2 && !seen {
                reads.push(Trace::read(cs.start, Part::Sig));
            }
            if full {
                for c in cs {
                    reads.push(Trace::read(c, Part::Value));
                    reads.push(Trace::read(c, Part::Hints));
                }
            }
            let set = self.implied(y, full);
            let mut push = |z: u32| {
                // a key exists: every name is declared, before y
                if z != y && (z as usize) < n {
                    stack.push((z, !statickey::sig_only(src.kind(z))));
                }
            };
            for &z in self.names(y, false).0.iter() {
                push(z);
            }
            if full {
                for &z in self.names(y, true).0.iter() {
                    push(z);
                }
            }
            for (i, &e) in self.implied_decl.iter().enumerate() {
                if set >> i & 1 != 0 {
                    push(e);
                }
            }
        }
        reads.sort_unstable();
        reads.dedup();
        reads
    }
}

/// The allow-lists of the sampled declarations `ds` of S' (sorted), from
/// K' (`k`, bound to S') and `src`, on `threads` threads; with the number
/// of declarations of S' walked (sig and value apart). Empty `ds`: nothing
/// is asked of `src`.
pub fn allow_lists(
    src: &dyn Source,
    k: &kompot::Kompot,
    ds: &[u32],
    threads: usize,
) -> Result<(Vec<Vec<u64>>, usize), String> {
    if ds.is_empty() {
        return Ok((Vec::new(), 0));
    }
    let a = Allow::new(src, &k.producer);
    let r = a.reads_all(ds, |d| &k.traces[d as usize], threads)?;
    Ok((r, a.walked()))
}
