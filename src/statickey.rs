//! The static key (Kompot section 7.2): a Merkle hash of a declaration's
//! own parts and of the keys of every declaration its records name, values
//! included, so that equal keys in two Susz files mean the same content
//! all the way down. `carry` uses it as the floor under the traces: a
//! definition, theorem or opaque whose trace does not carry it still
//! carries when its key is equal (section 7.1).
//!
//! No kernel and no trace: only the parts of the file's constants
//! ([`crate::parts::parts`]) and the names of its records
//! ([`crate::parts::named`]). Names a kernel makes up itself, not taken
//! from a term (a literal's type, the constructors a literal unfolds to,
//! `Bool.true` from `Nat.beq`), are the **implied references** of the
//! declaration whose records hold the term that makes the kernel make them
//! up ([`TRIGGERS`]).

use crate::kompot::{name, Component};
use crate::parts::{
    self, by_levels_in, same_segment_of, Named, Parts, Slots, LIT_BYTE_ARRAY_SIG, LIT_BYTE_ARRAY_VAL,
    LIT_NAT_SIG, LIT_NAT_VAL, LIT_STR_SIG, LIT_STR_VAL, UNDECLARED,
};
use sha2::{Digest, Sha256};

/// A static key: a full SHA-256.
pub type Key = [u8; 32];

/// The names a kernel makes up, in the order they are hashed (section 7.2).
pub const IMPLIED: &[&[&str]] = &[
    &["Nat"],
    &["Nat", "zero"],
    &["Nat", "succ"],
    &["String"],
    &["String", "ofList"],
    &["List"],
    &["List", "nil"],
    &["List", "cons"],
    &["Char"],
    &["Char", "ofNat"],
    &["Bool"],
    &["Bool", "true"],
    &["Bool", "false"],
    &["Eq"],
    &["ByteArray"],
    &["Array"],
    &["Array", "mk"],
    &["UInt8"],
    &["UInt8", "ofNat"],
];

/// The Nat operations both kernels compute on literals, giving a literal:
/// a constant of one of these names in a declaration's records is a
/// trigger.
pub const NAT_OPS: &[&str] = &[
    "add",
    "sub",
    "mul",
    "div",
    "mod",
    "gcd",
    "land",
    "lor",
    "xor",
    "shiftLeft",
    "shiftRight",
    "pow",
];

/// The Nat decisions both kernels compute on literals, giving `Bool.true`
/// or `Bool.false`.
pub const NAT_DECISIONS: &[&str] = &["beq", "ble"];

const NAT_SET: u32 = 0b111;
// Array.mk (List.cons (UInt8.ofNat n) ... List.nil) and its types.
const BYTE_ARRAY_SET: u32 = NAT_SET | (0b111 << 5) | (0b1_1111 << 14);
// Include both the earlier String.ofList expansion and Lean 4.38's
// projection of field zero to a byte array literal.
const STR_SET: u32 = 0b11_1111_1111 | BYTE_ARRAY_SET;
const BOOL_SET: u32 = 0b1_1100_0000_0000;
const EQ_SET: u32 = 0b10_0000_0000_0000;

/// The constructors of Nat a kernel turns into literals by name (a held
/// `Nat.zero` is the literal 0, `Nat.succ` of a literal a literal): a
/// constant of one of these names is a trigger.
pub const NAT_CTORS: &[&str] = &["zero", "succ"];

/// The function a kernel turns into a String literal by name, when it
/// compares a held `String.ofList` with a literal: a trigger.
pub const STR_CTORS: &[&[&str]] = &[&["String", "ofList"]];

/// What makes a kernel make names up, and which ([`IMPLIED`], by bit): the
/// union over Gruszka and Pestka (section 7.2's table). Hashed into every
/// key ([`tag`]), so a change of the table changes every key.
pub const TRIGGERS: &[(&str, u32)] = &[
    // the literal's type, and the constructors it unfolds to
    ("a Nat literal", NAT_SET),
    // the literal's type, String.ofList of List.cons/nil of Char.ofNat of
    // Nat literals
    ("a String literal", STR_SET),
    // the result: a literal
    ("a constant naming a Nat operation", NAT_SET),
    // the result: Bool.true or Bool.false
    ("a constant naming a Nat decision", NAT_SET | BOOL_SET),
    // the quotient's types are built over Eq
    ("a quotient declaration", EQ_SET),
    // a held Nat.zero or Nat.succ is made a literal
    ("a constant naming Nat.zero or Nat.succ", NAT_SET),
    // a held String.ofList is compared with a String literal
    ("a constant naming String.ofList", STR_SET),
    ("a ByteArray literal", BYTE_ARRAY_SET),
];

const T_NAT_LIT: usize = 0;
const T_STR_LIT: usize = 1;
const T_NAT_OP: usize = 2;
const T_NAT_DEC: usize = 3;
const T_QUOT: usize = 4;
const T_NAT_CTOR: usize = 5;
const T_STR_CTOR: usize = 6;
const T_BYTE_ARRAY_LIT: usize = 7;

/// The names a kernel may look up or match by name (PRODUCER's `builtins`)
/// for `carry` to use the static layer with its file (section 7.2): the
/// names the table makes up ([`IMPLIED`]), the names whose constants are
/// triggers (the Nat operations and decisions, [`NAT_CTORS`],
/// [`STR_CTORS`]), and the names a kernel only compares with the names of
/// terms it holds, or looks up only in the check of a declaration the key
/// never carries (`Eq.refl`, in a quotient's check). A producer that lists
/// any other name makes up a name the table does not know: `carry` carries
/// none of its declarations by the key.
pub const HELD_ONLY: &[&[&str]] = &[
    &["Eq", "refl"],
    &["Quot"],
    &["Quot", "mk"],
    &["Quot", "lift"],
    &["Quot", "ind"],
    &["outParam"],
    &["semiOutParam"],
    &["optParam"],
    &["autoParam"],
    &["eagerReduce"],
    &["dontcare"],
];

/// Whether the static key knows every name `builtins` lists (a PRODUCER's,
/// section 7.2): the first it does not know, if any.
pub fn unknown_builtin(builtins: &[crate::kompot::Name]) -> Option<&crate::kompot::Name> {
    let mut known: Vec<crate::kompot::Name> = IMPLIED.iter().map(|n| name(n)).collect();
    for op in NAT_OPS.iter().chain(NAT_DECISIONS).chain(NAT_CTORS) {
        known.push(name(&["Nat", op]));
    }
    known.extend(STR_CTORS.iter().chain(HELD_ONLY).map(|n| name(n)));
    builtins.iter().find(|b| !known.contains(b))
}

/// The tag every key starts with: the version and the trigger table.
pub fn tag() -> Key {
    let mut h = Sha256::new();
    h.update(b"susz kompot static key 0\n");
    for (t, set) in TRIGGERS {
        h.update(t.as_bytes());
        h.update(b":");
        for (i, n) in IMPLIED.iter().enumerate() {
            if set >> i & 1 != 0 {
                h.update(b" ");
                h.update(n.join(".").as_bytes());
            }
        }
        h.update(b"\n");
    }
    h.finalize().into()
}

/// Which trigger constants a declaration's records name ([`implied_set`]).
#[derive(Debug, Clone, Copy, Default)]
pub struct Named3 {
    pub nat_op: bool,
    pub nat_dec: bool,
    pub nat_ctor: bool,
    pub str_ctor: bool,
}

/// The implied names of a declaration, as a bit set over [`IMPLIED`],
/// from its literal bits ([`Named::lits`]), the trigger constants its
/// records name, and its kind. `value`: the value's literals count too (a
/// full key; an opaque's sig key does not; the names are the caller's, of
/// the same records).
pub fn implied_set(lits: u8, names: Named3, kind: u8, value: bool) -> u32 {
    let mut lit_nat = lits & LIT_NAT_SIG != 0;
    let mut lit_str = lits & LIT_STR_SIG != 0;
    let mut lit_bytes = lits & LIT_BYTE_ARRAY_SIG != 0;
    if value {
        lit_nat |= lits & LIT_NAT_VAL != 0;
        lit_str |= lits & LIT_STR_VAL != 0;
        lit_bytes |= lits & LIT_BYTE_ARRAY_VAL != 0;
    }
    let mut set = 0;
    for (i, on) in [
        (T_NAT_LIT, lit_nat),
        (T_STR_LIT, lit_str),
        (T_BYTE_ARRAY_LIT, lit_bytes),
        (T_NAT_OP, names.nat_op),
        (T_NAT_DEC, names.nat_dec),
        (T_QUOT, kind == 4),
        (T_NAT_CTOR, names.nat_ctor),
        (T_STR_CTOR, names.str_ctor),
    ] {
        if on {
            set |= TRIGGERS[i].1;
        }
    }
    set
}

/// Declarations whose key is only their sig key when another declaration
/// names them: opaques (no kernel unfolds one). Theorems are unfolded and
/// count whole.
pub fn sig_only(kind: u8) -> bool {
    kind == 3
}

/// Whether `carry` may carry a declaration of this kind by its key:
/// definitions, theorems (in MAIN or in a block) and opaques.
pub fn keyed_kind(kind: u8) -> bool {
    matches!(kind, 1 | 2 | 3 | 6)
}

/// Every declaration's keys. `None`: no key (a name it reaches is not
/// declared before it, or an implied name is declared at or after it).
#[derive(Debug, Clone, Default)]
pub struct Keys {
    /// The key: own parts, values included, and the keys of every name.
    pub key: Vec<Option<Key>>,
    /// For an opaque, its sig key (its value and the names only its value
    /// reaches left out): what a declaration naming it hashes. `None` for
    /// the others.
    pub sig_key: Vec<Option<Key>>,
    /// Per declaration, its implied names ([`IMPLIED`] by bit), value
    /// included.
    pub implied: Vec<u32>,
    /// The same, of the records of its sig names only (what an opaque's
    /// sig key hashes).
    pub implied_sig: Vec<u32>,
    /// Per [`IMPLIED`] name, the declaration that declares it, or
    /// [`UNDECLARED`].
    pub implied_decl: Vec<u32>,
}

/// Every declaration's keys in a file, from its parts and the names of its
/// records. Each key needs the keys of the declarations it names, all
/// before it: [`keys_threads`] with one thread, one pass in file order.
pub fn keys(p: &Parts, n: &Named) -> Keys {
    keys_threads(p, n, 1)
}

/// [`keys`] on `threads` threads: each declaration's implied names first
/// (its own records only), then the keys by height ([`by_levels`]): a
/// declaration's height is one more than the highest of the declarations
/// before it in its segment whose keys its key hashes (the names of its
/// records, its implied names' declarations), so the keys of one height of
/// a segment are independent and hashed in parallel. A key is a function of the
/// declarations it hashes, whatever the order they are hashed in.
pub fn keys_threads(p: &Parts, n: &Named, threads: usize) -> Keys {
    keys_in(p, n, threads, parts::SEGMENT)
}

/// [`keys_threads`] with segments of `segment` declarations (tests: the
/// keys are the same whatever the segments).
#[doc(hidden)]
pub fn keys_in(p: &Parts, n: &Named, threads: usize, segment: usize) -> Keys {
    let nd = p.decls();
    let Implied {
        implied,
        implied_sig,
        implied_decl,
    } = implied(p, n, threads);
    let sets: Vec<(u32, u32)> = implied
        .iter()
        .zip(&implied_sig)
        .map(|(&a, &b)| (a, b))
        .collect();
    // heights in a segment ([`by_levels`]): what a key reads is declared
    // before it, so one pass
    let mut height = vec![0u32; nd];
    for d in 0..nd {
        let (full, sig) = sets[d];
        let mut h = 0;
        let d32 = d as u32;
        let mut dep = |x: u32| {
            if x < d32 && same_segment_of(segment, x as usize, d) {
                h = h.max(height[x as usize] + 1);
            }
        };
        for &x in n.sig.get(d32).iter().chain(n.val.get(d32)) {
            dep(x);
        }
        for (i, &e) in implied_decl.iter().enumerate() {
            if (full | sig) >> i & 1 != 0 {
                dep(e);
            }
        }
        height[d] = h;
    }
    let key = Slots::new(nd, None);
    let sig_key = Slots::new(nd, None);
    {
        // reads the keys of the declarations before, each of a lower
        // height
        let view = Done {
            key: &key,
            sig_key: &sig_key,
            kinds: &n.kinds,
            implied_decl: &implied_decl,
        };
        let (sets, view, tag) = (&sets, &view, &tag());
        by_levels_in(segment, threads, &height, Vec::new, |deps, d| {
            let (full_set, sig_set) = sets[d];
            let d = d as u32;
            let (sig, val) = (n.sig.get(d), n.val.get(d));
            let full = one(p, view, tag, d, true, &[sig, val], full_set, deps);
            let sk = if sig_only(n.kinds[d as usize]) {
                one(p, view, tag, d, false, &[sig], sig_set, deps)
            } else {
                None
            };
            // SAFETY: declaration d's slots, written by its job alone
            unsafe {
                key.set(d as usize, full);
                sig_key.set(d as usize, sk);
            }
        });
    }
    Keys {
        key: key.into_vec(),
        sig_key: sig_key.into_vec(),
        implied,
        implied_sig,
        implied_decl,
    }
}

/// Every declaration's implied names ([`IMPLIED`] by bit), of its records
/// and of the records of its sig names only, and the declaration that
/// declares each implied name: the part of [`Keys`] that is not hashed,
/// all a Merkle closure needs (section 7.1).
#[derive(Debug, Clone, Default)]
pub struct Implied {
    pub implied: Vec<u32>,
    pub implied_sig: Vec<u32>,
    pub implied_decl: Vec<u32>,
}

/// [`Implied`] of a file, each declaration's from its own records, on
/// `threads` threads.
pub fn implied(p: &Parts, n: &Named, threads: usize) -> Implied {
    let nd = p.decls();
    let decl_of = |nm: &[Component]| {
        p.lookup(&parts::name_hash(nm))
            .map_or(UNDECLARED, |c| p.decl_of(c))
    };
    let implied_decl: Vec<u32> = IMPLIED.iter().map(|x| decl_of(&name(x))).collect();
    let decls_of = |names: &[Vec<Component>]| {
        let mut v: Vec<u32> = names
            .iter()
            .map(|n| decl_of(n))
            .filter(|&d| d != UNDECLARED)
            .collect();
        v.sort_unstable();
        v
    };
    let nat =
        |ops: &[&str]| -> Vec<Vec<Component>> { ops.iter().map(|op| name(&["Nat", op])).collect() };
    let nat_ops = decls_of(&nat(NAT_OPS));
    let nat_decs = decls_of(&nat(NAT_DECISIONS));
    let nat_ctors = decls_of(&nat(NAT_CTORS));
    let str_ctors = decls_of(&STR_CTORS.iter().map(|n| name(n)).collect::<Vec<_>>());
    // per declaration: its implied names, value included and of the sig
    // names' records only
    let sets: Vec<(u32, u32)> = parts::par_map(threads, nd, |d| {
        let d = d as u32;
        let kind = n.kinds[d as usize];
        let lits = n.lits[d as usize];
        let (sig, val) = (n.sig.get(d), n.val.get(d));
        let any =
            |l: &[u32], t: &[u32]| !t.is_empty() && l.iter().any(|x| t.binary_search(x).is_ok());
        let of = |l: &[u32]| Named3 {
            nat_op: any(l, &nat_ops),
            nat_dec: any(l, &nat_decs),
            nat_ctor: any(l, &nat_ctors),
            str_ctor: any(l, &str_ctors),
        };
        let (ns, nv) = (of(sig), of(val));
        let both = Named3 {
            nat_op: ns.nat_op || nv.nat_op,
            nat_dec: ns.nat_dec || nv.nat_dec,
            nat_ctor: ns.nat_ctor || nv.nat_ctor,
            str_ctor: ns.str_ctor || nv.str_ctor,
        };
        (
            implied_set(lits, both, kind, true),
            implied_set(lits, ns, kind, false),
        )
    });
    Implied {
        implied: sets.iter().map(|s| s.0).collect(),
        implied_sig: sets.iter().map(|s| s.1).collect(),
        implied_decl,
    }
}

/// The keys of the declarations hashed so far, for [`one`].
struct Done<'a> {
    key: &'a Slots<Option<Key>>,
    sig_key: &'a Slots<Option<Key>>,
    kinds: &'a [u8],
    implied_decl: &'a [u32],
}

impl Done<'_> {
    /// The key of a declaration a key names: an opaque's sig key,
    /// another's key. Only of a declaration before, of a lower height if
    /// in the same segment.
    fn named_key(&self, x: u32) -> Option<Key> {
        // SAFETY: x is before, of a lower height if in the same segment:
        // its slots were written before ([`by_levels`])
        unsafe {
            if sig_only(self.kinds[x as usize]) {
                self.sig_key.get(x as usize)
            } else {
                self.key.get(x as usize)
            }
        }
    }
}

/// Declaration `d`'s key (`full`) or sig key, from the keys of the
/// declarations before it: the tag, a byte for which, every constant's
/// parts (name, sig, value unless sig only, hints), the sorted keys of
/// the declarations its `lists` name, then each implied name of `set` in
/// [`IMPLIED`] order, its index and either its declaration's key or ABSENT.
#[allow(clippy::too_many_arguments)]
fn one(
    p: &Parts,
    k: &Done<'_>,
    tag: &Key,
    d: u32,
    full: bool,
    lists: &[&[u32]],
    set: u32,
    deps: &mut Vec<Key>,
) -> Option<Key> {
    deps.clear();
    for l in lists {
        for &x in *l {
            if x == d {
                continue;
            }
            // UNDECLARED is above every declaration: fail closed
            if x > d {
                return None;
            }
            deps.push(k.named_key(x)?);
        }
    }
    let mut h = Sha256::new();
    h.update(tag);
    h.update([if full { 1u8 } else { 2 }]);
    let cs = p.decl_consts(d);
    h.update((cs.len() as u64).to_le_bytes());
    for c in cs {
        let c = &p.consts[c as usize];
        h.update(c.name);
        h.update(c.sig);
        if full {
            h.update(c.value);
        }
        h.update(c.hints);
    }
    deps.sort_unstable();
    deps.dedup();
    h.update((deps.len() as u64).to_le_bytes());
    for x in deps.iter() {
        h.update(x);
    }
    h.update([set.count_ones() as u8]);
    for (i, &e) in k.implied_decl.iter().enumerate() {
        if set >> i & 1 == 0 {
            continue;
        }
        h.update([i as u8]);
        if e == UNDECLARED {
            // ABSENT: declared nowhere in the file
            h.update([0u8]);
        } else if e < d {
            h.update([1u8]);
            h.update(k.named_key(e)?);
        } else if e == d {
            // declared by D itself (the Nat block names Nat.zero): its
            // own parts cover it
            h.update([2u8]);
        } else {
            // declared after d: no key
            return None;
        }
    }
    Some(h.finalize().into())
}
