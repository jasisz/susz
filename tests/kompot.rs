// `susz kompot carry` (docs/kompot.md section 7) on small exports packed
// here: what carries, and why what does not.

use std::collections::HashMap;
use std::path::PathBuf;
use susz::allow::FileSource;
use susz::carry::{carry, Allow, Reason, Summary};

/// The allow-lists of S' (`s`) from its file ([`FileSource`]).
fn allow_of<'a>(s: &'a [u8], p: &susz::kompot::Producer) -> Allow<'a> {
    Allow::new(Box::leak(Box::new(FileSource::new(s).unwrap())), p)
}
use susz::kompot::{self, name, sha256, Binding, Counts, Kompot, Outcome, Part, Producer, Trace};
use susz::pack::{pack_to_vec, Options};
use susz::parts::{self, Parts};

#[derive(Clone)]
enum E {
    Sort(u8),
    C(&'static str),
    App(Box<E>, Box<E>),
    Nat(u64),
    Str(&'static str),
    /// `forallE`: binder name, binder info, type, body
    Pi(&'static str, &'static str, Box<E>, Box<E>),
    /// `letE`: binder name, type, value, body
    Let(&'static str, Box<E>, Box<E>, Box<E>),
}

fn c(n: &'static str) -> E {
    E::C(n)
}
fn app(f: E, a: E) -> E {
    E::App(Box::new(f), Box::new(a))
}

#[derive(Clone)]
enum D {
    Axiom(&'static str, E),
    /// name, type, value, height
    Def(&'static str, E, E, u64),
    Thm(&'static str, E, E),
    /// name, type, value
    Opaque(&'static str, E, E),
    /// `I`, `I.mk`, `I.rec`
    Ind(&'static str),
    /// a quotient declaration (kind type): name, type
    Quot(&'static str, E),
}

/// An ndjson export of `decls`, 3.2 with flagged blocks if `flagged`.
fn export(decls: &[D], flagged: bool) -> String {
    let mut out = vec![format!(
        "{{\"meta\":{{\"format\":{{\"version\":\"{}\"}}}}}}",
        if flagged { "3.2.0" } else { "3.1.0" }
    )];
    let mut names: HashMap<String, u32> = HashMap::new();
    let mut exprs: HashMap<String, u32> = HashMap::new();
    fn nm(out: &mut Vec<String>, names: &mut HashMap<String, u32>, n: &str) -> u32 {
        if let Some(&i) = names.get(n) {
            return i;
        }
        let (pre, last) = match n.rfind('.') {
            Some(k) => (nm(out, names, &n[..k]), &n[k + 1..]),
            None => (0, n),
        };
        let i = names.len() as u32 + 1;
        out.push(format!(
            "{{\"in\":{i},\"str\":{{\"pre\":{pre},\"str\":\"{last}\"}}}}"
        ));
        names.insert(n.to_string(), i);
        i
    }
    fn ex(
        out: &mut Vec<String>,
        names: &mut HashMap<String, u32>,
        exprs: &mut HashMap<String, u32>,
        e: &E,
    ) -> u32 {
        let body = match e {
            E::Sort(0) => "\"sort\":0".to_string(),
            E::Sort(_) => {
                if !exprs.contains_key("level1") {
                    out.push("{\"il\":1,\"succ\":0}".into());
                    exprs.insert("level1".into(), 1);
                }
                "\"sort\":1".to_string()
            }
            E::C(n) => format!("\"const\":{{\"name\":{},\"us\":[]}}", nm(out, names, n)),
            E::App(f, a) => {
                let f = ex(out, names, exprs, f);
                let a = ex(out, names, exprs, a);
                format!("\"app\":{{\"arg\":{a},\"fn\":{f}}}")
            }
            E::Pi(n, bi, t, b) => {
                let t = ex(out, names, exprs, t);
                let b = ex(out, names, exprs, b);
                let n = nm(out, names, n);
                format!("\"forallE\":{{\"binderInfo\":\"{bi}\",\"body\":{b},\"name\":{n},\"type\":{t}}}")
            }
            E::Let(n, t, v, b) => {
                let t = ex(out, names, exprs, t);
                let v = ex(out, names, exprs, v);
                let b = ex(out, names, exprs, b);
                let n = nm(out, names, n);
                format!("\"letE\":{{\"body\":{b},\"name\":{n},\"nondep\":false,\"type\":{t},\"value\":{v}}}")
            }
            E::Nat(k) => format!("\"natVal\":\"{k}\""),
            E::Str(x) => format!("\"strVal\":\"{x}\""),
        };
        if let Some(&i) = exprs.get(&body) {
            return i;
        }
        let i = exprs.keys().filter(|k| *k != "level1").count() as u32;
        out.push(format!("{{\"ie\":{i},{body}}}"));
        exprs.insert(body, i);
        i
    }
    for d in decls {
        let line = match d {
            D::Axiom(n, t) => {
                let t = ex(&mut out, &mut names, &mut exprs, t);
                let n = nm(&mut out, &mut names, n);
                format!("{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":{n},\"type\":{t}}}}}")
            }
            D::Def(n, t, v, h) => {
                let t = ex(&mut out, &mut names, &mut exprs, t);
                let v = ex(&mut out, &mut names, &mut exprs, v);
                let n = nm(&mut out, &mut names, n);
                format!("{{\"def\":{{\"all\":[{n}],\"hints\":{{\"regular\":{h}}},\"levelParams\":[],\"name\":{n},\"safety\":\"safe\",\"type\":{t},\"value\":{v}}}}}")
            }
            D::Thm(n, t, v) => {
                let t = ex(&mut out, &mut names, &mut exprs, t);
                let v = ex(&mut out, &mut names, &mut exprs, v);
                let n = nm(&mut out, &mut names, n);
                format!("{{\"thm\":{{\"all\":[{n}],\"levelParams\":[],\"name\":{n},\"type\":{t},\"value\":{v}}}}}")
            }
            D::Opaque(n, t, v) => {
                let t = ex(&mut out, &mut names, &mut exprs, t);
                let v = ex(&mut out, &mut names, &mut exprs, v);
                let n = nm(&mut out, &mut names, n);
                format!("{{\"opaque\":{{\"all\":[{n}],\"isUnsafe\":false,\"levelParams\":[],\"name\":{n},\"type\":{t},\"value\":{v}}}}}")
            }
            D::Quot(n, t) => {
                let t = ex(&mut out, &mut names, &mut exprs, t);
                let n = nm(&mut out, &mut names, n);
                format!("{{\"quot\":{{\"kind\":\"type\",\"levelParams\":[],\"name\":{n},\"type\":{t}}}}}")
            }
            D::Ind(i) => {
                let s0 = ex(&mut out, &mut names, &mut exprs, &E::Sort(0));
                let mk = format!("{i}.mk");
                let rec = format!("{i}.rec");
                let tn = nm(&mut out, &mut names, i);
                let mkn = nm(&mut out, &mut names, &mk);
                let recn = nm(&mut out, &mut names, &rec);
                let ct = ex(
                    &mut out,
                    &mut names,
                    &mut exprs,
                    &E::C(Box::leak(i.to_string().into_boxed_str())),
                );
                // a rule's rhs: bvar 0
                let b0 = match exprs.get("\"bvar\":0") {
                    Some(&x) => x,
                    None => {
                        let k = exprs.keys().filter(|k| *k != "level1").count() as u32;
                        out.push(format!("{{\"ie\":{k},\"bvar\":0}}"));
                        exprs.insert("\"bvar\":0".into(), k);
                        k
                    }
                };
                let flags = if flagged {
                    "\"hasEta\":false,\"hasLargeElim\":true,\"hasProjections\":false,\"isImpredicative\":false,\"isK\":true,"
                } else {
                    ""
                };
                format!("{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{tn},\"isUnsafe\":false,\"levelParams\":[],\"name\":{mkn},\"numFields\":0,\"numParams\":0,\"type\":{ct}}}],\"recs\":[{{\"all\":[{tn}],\"isUnsafe\":false,\"k\":true,\"levelParams\":[],\"name\":{recn},\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":[{{\"ctor\":{mkn},\"nfields\":0,\"rhs\":{b0}}}],\"type\":{s0}}}],\"types\":[{{\"all\":[{tn}],\"ctors\":[{mkn}],{flags}\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{tn},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{s0}}}]}}}}")
            }
        };
        out.push(line);
    }
    out.join("\n") + "\n"
}

fn tmp(name: &str) -> String {
    static N: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kompot-{}-{n}-{name}", std::process::id()))
        .to_string_lossy()
        .into_owned()
}

fn pack(decls: &[D], flagged: bool) -> Vec<u8> {
    let p = tmp("x.ndjson");
    std::fs::write(&p, export(decls, flagged)).unwrap();
    let (b, _) = pack_to_vec(
        &p,
        &Options {
            threads: 1,
        },
    )
    .unwrap_or_else(|e| panic!("pack: {e}"));
    let _ = std::fs::remove_file(&p);
    b
}

fn dn(s: &str) -> kompot::Name {
    name(&s.split('.').collect::<Vec<_>>())
}

/// The base export: an axiom, an inductive, f (read by value by g, by
/// hints by h, named in k's type), g, a theorem t naming g, unrelated u.
fn base() -> Vec<D> {
    vec![
        D::Axiom("A", E::Sort(1)),
        D::Ind("I"),
        D::Def("f", E::Sort(1), c("A"), 1),
        D::Def("g", E::Sort(1), app(c("f"), c("I.mk")), 2),
        D::Def("h", E::Sort(1), c("f"), 2),
        D::Axiom("k", app(c("f"), E::Nat(7))),
        D::Thm("t", E::Sort(0), app(c("g"), c("I.mk"))),
        D::Axiom("u", E::Sort(0)),
    ]
}

/// Builtins of the K's below: `Nat` (absent in g's trace), `Eq`.
fn builtins() -> Vec<kompot::Name> {
    vec![dn("Nat"), dn("Eq")]
}

struct Tr {
    reads: Vec<(&'static str, Part)>,
    absent: Vec<u32>,
    uncarryable: bool,
    recheck: bool,
    outcome: Outcome,
}

fn tr(reads: Vec<(&'static str, Part)>) -> Tr {
    Tr {
        reads,
        absent: vec![],
        uncarryable: false,
        recheck: false,
        outcome: Outcome::Accepted,
    }
}

/// The names the tests look declarations up by.
const NAMES: [&str; 17] = [
    "A", "I", "f", "g", "h", "k", "t", "u", "v", "Nat", "X", "D", "E", "foo", "late", "Y", "Z",
];

/// K for S with the traces a kernel would list: by declaration name;
/// declarations not given are accepted with no listed reads.
fn kompot_for(s: &[u8], mut traces: HashMap<&'static str, Tr>) -> Kompot {
    let p = parts::parts(s, 2).unwrap();
    let ci = |n: &str| p.lookup(&parts::name_hash(&dn(n)));
    let mut outcomes = Vec::new();
    let mut ts = Vec::new();
    for d in 0..p.decls() as u32 {
        let first = p.decl_consts(d).start;
        let n = NAMES.into_iter().find(|n| ci(n) == Some(first));
        let t = n
            .and_then(|n| traces.remove(n))
            .unwrap_or_else(|| tr(vec![]));
        outcomes.push(t.outcome);
        let mut reads: Vec<u64> = t
            .reads
            .iter()
            .map(|(n, part)| Trace::read(ci(n).unwrap(), *part))
            .collect();
        reads.sort();
        ts.push(Trace {
            uncarryable: t.uncarryable,
            recheck: t.recheck,
            untraced: false,
            reads,
            absent: t.absent,
        });
    }
    Kompot {
        binding: Binding {
            susz_sha256: sha256(s),
            carried_from: [0; 32],
        },
        producer: Producer {
            kernel: "test".into(),
            version: "0".into(),
            build: [1; 32],
            settings: vec![],
            workers: 1,
            implicit_builtins: false,
            builtins: builtins(),
        },
        counts: Counts {
            consts: p.consts.len() as u32,
            decls: p.decls() as u32,
            names: p.names,
        },
        outcomes,
        traces: ts,
    }
}

fn base_traces() -> HashMap<&'static str, Tr> {
    let mut m = HashMap::new();
    m.insert(
        "g",
        Tr {
            absent: vec![0],
            ..tr(vec![("f", Part::Value), ("I.mk", Part::Sig)])
        },
    );
    m.insert("h", tr(vec![("f", Part::Hints)]));
    m.insert("t", tr(vec![("g", Part::Sig)]));
    m
}

/// Carries base's K to `s2`; K' read back, the summary, and the outcome of
/// each named declaration of S'.
fn run(s2: &[u8]) -> (Kompot, Summary, HashMap<&'static str, Outcome>) {
    run_from(&pack(&base(), false), base_traces(), s2)
}

fn run_from(
    s: &[u8],
    traces: HashMap<&'static str, Tr>,
    s2: &[u8],
) -> (Kompot, Summary, HashMap<&'static str, Outcome>) {
    let k = kompot_for(s, traces);
    let (k2, sum) = carry(s, &k, s2, 2).unwrap();
    let back = Kompot::read(&k2.to_bytes()).unwrap();
    assert_eq!(back, k2);
    assert_eq!(k2.binding.carried_from, sha256(s));
    assert_eq!(k2.binding.susz_sha256, sha256(s2));
    let p2 = parts::parts(s2, 1).unwrap();
    let mut by = HashMap::new();
    for n in NAMES {
        if let Some(c) = p2.lookup(&parts::name_hash(&dn(n))) {
            by.insert(n, k2.outcomes[p2.decl_of(c) as usize]);
        }
    }
    (k2, sum, by)
}

fn not_carried(by: &HashMap<&'static str, Outcome>) -> Vec<&'static str> {
    let mut v: Vec<_> = by
        .iter()
        .filter(|(_, o)| **o != Outcome::Carried)
        .map(|(n, _)| *n)
        .collect();
    v.sort();
    v
}

fn reason(sum: &Summary, r: Reason) -> u64 {
    sum.by_reason[r.index()]
}

fn with(f: impl Fn(&mut Vec<D>)) -> Vec<u8> {
    let mut d = base();
    f(&mut d);
    pack(&d, false)
}

fn set(d: &mut [D], n: &str, x: D) {
    let i = d
        .iter()
        .position(|y| match y {
            D::Axiom(m, _)
            | D::Def(m, ..)
            | D::Thm(m, ..)
            | D::Opaque(m, ..)
            | D::Ind(m)
            | D::Quot(m, _) => *m == n,
        })
        .unwrap();
    d[i] = x;
}

#[test]
fn unchanged_carries_everything() {
    let s = pack(&base(), false);
    let (k2, sum, by) = run(&s);
    assert_eq!(sum.carried, sum.decls);
    assert_eq!(sum.to_check, 0);
    assert!(not_carried(&by).is_empty());
    // traces come along with their listed reads only (no closure); every
    // outcome is 5
    let k = kompot_for(&s, base_traces());
    assert_eq!(k2.traces, k.traces);
    assert!(k2.outcomes.iter().all(|o| *o == Outcome::Carried));
    // the trap's allow-list, derived from S' and K': the listed reads and
    // closure sig reads beside them
    let allow = allow_of(&s, &k2.producer);
    let ds: Vec<u32> = (0..k2.traces.len() as u32).collect();
    let all = allow.reads_all(&ds, |d| &k2.traces[d as usize], 2).unwrap();
    for (d, (a, b)) in k.traces.iter().zip(&all).enumerate() {
        assert!(a.reads.iter().all(|x| b.contains(x)));
        assert!(b.iter().all(|x| a.reads.contains(x) || x & 3 == 0));
        assert_eq!(*b, allow.reads(d as u32, &k2.traces[d]).unwrap());
    }
    // and a carried K' carries again: outcome 5 is accepted, the same
    // traces
    let (k3, sum) = carry(&s, &k2, &s, 1).unwrap();
    assert_eq!(sum.carried, sum.decls);
    assert_eq!(k3.traces, k2.traces);
}

#[test]
fn a_value_change_uncarries_its_readers_only() {
    let s2 = with(|d| set(d, "f", D::Def("f", E::Sort(1), c("u"), 1)));
    let (_, sum, by) = run(&s2);
    // f itself, and g, which read f's value; h read only hints, k names f
    // (its sig, unchanged), t read g's sig
    assert_eq!(not_carried(&by), vec!["f", "g"]);
    assert_eq!(reason(&sum, Reason::OwnChanged), 1);
    assert_eq!(reason(&sum, Reason::ReadChanged(Part::Value)), 1);
}

#[test]
fn a_hints_change_matters_to_readers_of_hints() {
    let s2 = with(|d| set(d, "f", D::Def("f", E::Sort(1), c("A"), 5)));
    let (_, sum, by) = run(&s2);
    // f's own hints count (condition 3); h read them; g read the value
    assert_eq!(not_carried(&by), vec!["f", "h"]);
    assert_eq!(reason(&sum, Reason::ReadChanged(Part::Hints)), 1);
}

fn let_(n: &'static str) -> E {
    E::Let(n, Box::new(E::Sort(1)), Box::new(c("A")), Box::new(c("A")))
}

fn pi(n: &'static str, bi: &'static str) -> E {
    E::Pi(n, bi, Box::new(c("A")), Box::new(c("A")))
}

// Outside inductive blocks (section 5), renaming a binder
// (forallE, letE), as a new Lean does with hygienic names, changes no
// part; its binder info does.
#[test]
fn binder_names_outside_inductive_blocks_are_not_parts() {
    let at = |n: &'static str, bi: &'static str| {
        pack(
            &[
                D::Axiom("A", E::Sort(1)),
                D::Def("f", E::Sort(1), pi(n, bi), 1),
                D::Axiom("k", app(c("f"), c("A"))),
                // a binder in a type (sig) and in a proof
                D::Axiom("ax", pi(n, bi)),
                D::Thm("t", pi(n, bi), pi(n, bi)),
                // a let binder in a value and in a type
                D::Def("l", let_(n), let_(n), 1),
            ],
            false,
        )
    };
    let s = at("x", "default");
    let p = parts::parts(&s, 1).unwrap();
    let renamed = parts::parts(&at("_hyg_4166128388", "default"), 1).unwrap();
    assert_eq!(p.consts, renamed.consts);
    let implicit = parts::parts(&at("x", "implicit"), 1).unwrap();
    assert_ne!(p.consts[1].value, implicit.consts[1].value);
    assert_eq!(p.consts[1].sig, implicit.consts[1].sig);
    assert_ne!(p.consts[3].sig, implicit.consts[3].sig);
}

#[test]
fn a_sig_change_uncarries_what_names_it() {
    let s2 = with(|d| {
        set(d, "f", D::Def("f", E::Sort(0), c("A"), 1));
    });
    let (_, sum, by) = run(&s2);
    // k names f in its type (an implicit read of f's sig); g read f's
    // value and h its hints, each implying its sig
    assert_eq!(not_carried(&by), vec!["f", "g", "h", "k"]);
    assert_eq!(reason(&sum, Reason::ReadChanged(Part::Sig)), 2);
    assert_eq!(reason(&sum, Reason::NamedChanged), 1);
}

#[test]
fn renaming_and_reordering() {
    // a new declaration first, u moved up, t after it: every constant
    // index moves, nothing that was read changes
    let s2 = {
        let mut d = base();
        let u = d.pop().unwrap();
        d.insert(0, D::Axiom("v", E::Sort(0)));
        d.insert(2, u);
        pack(&d, false)
    };
    let (k2, sum, by) = run(&s2);
    let allow = allow_of(&s2, &k2.producer);
    assert_eq!(sum.carried, sum.decls);
    assert_eq!(by.get("v"), Some(&Outcome::ToCheck));
    assert_eq!(sum.fresh, 1);
    // g's trace, renumbered: f's value and I.mk's sig in S' ids; its
    // allow-list adds its closure: f and I (named by its value), A (named
    // by f's value), each by its declaration's first constant
    let p2 = parts::parts(&s2, 1).unwrap();
    let ci = |n: &str| p2.lookup(&parts::name_hash(&dn(n))).unwrap();
    let g = p2.decl_of(ci("g"));
    let mut listed = vec![
        Trace::read(ci("f"), Part::Value),
        Trace::read(ci("I.mk"), Part::Sig),
    ];
    listed.sort();
    assert_eq!(k2.traces[g as usize].reads, listed);
    let mut want = vec![
        Trace::read(ci("f"), Part::Value),
        Trace::read(ci("I.mk"), Part::Sig),
        Trace::read(ci("f"), Part::Sig),
        Trace::read(ci("I"), Part::Sig),
        Trace::read(ci("A"), Part::Sig),
    ];
    want.sort();
    assert_eq!(allow.reads(g, &k2.traces[g as usize]).unwrap(), want);
    assert_eq!(k2.traces[g as usize].absent, vec![0]);
    // the new declaration is to check, with an empty trace
    let v = p2.decl_of(ci("v")) as usize;
    assert_eq!(k2.outcomes[v], Outcome::ToCheck);
    assert_eq!(k2.traces[v], Trace::default());

    // f moved after g: g's read is declared after it now
    let s3 = with(|d| {
        let f = d.remove(2);
        d.insert(3, f);
    });
    let (_, sum, by) = run(&s3);
    assert!(by["g"] == Outcome::ToCheck);
    assert_eq!(reason(&sum, Reason::ReadMissing), 1);
    // h names f in its value and comes after it still; k too
    assert_eq!(by["h"], Outcome::Carried);

    // f renamed: g's read is gone, h's and k's named constant gone
    let s4 = with(|d| {
        set(d, "f", D::Def("f2", E::Sort(1), c("A"), 1));
        set(d, "g", D::Def("g", E::Sort(1), app(c("f2"), c("I.mk")), 2));
    });
    let (_, sum, by) = run(&s4);
    assert_eq!(not_carried(&by), vec!["g", "h", "k"]);
    assert_eq!(reason(&sum, Reason::Gone), 1);
}

#[test]
fn an_absent_builtin_becoming_present() {
    // Nat declared before g: g looked it up and did not find it
    let before = with(|d| d.insert(0, D::Axiom("Nat", E::Sort(1))));
    let (_, sum, by) = run(&before);
    // the trace layer does not carry g; its static key does: no term of
    // g's closure makes a kernel look up Nat (no trigger, section 7.2), so
    // this trace's absence is one no kernel records (static_subset tests
    // that on real traces)
    assert_eq!(not_carried(&by), vec!["Nat"]);
    assert_eq!(reason(&sum, Reason::AbsentPresent), 1);
    assert_eq!(sum.carried_static, 1);
    // declared after g: g did not see it
    let after = with(|d| d.push(D::Axiom("Nat", E::Sort(1))));
    let (_, _, by) = run(&after);
    assert_eq!(not_carried(&by), vec!["Nat"]);
}

#[test]
fn a_flavour_change_uncarries_everything() {
    let s2 = pack(&base(), true);
    let (k2, sum, _) = run(&s2);
    assert_eq!(sum.carried, 0);
    assert_eq!(reason(&sum, Reason::Flavour), sum.decls);
    assert!(k2.outcomes.iter().all(|o| *o == Outcome::ToCheck));
    assert!(k2.traces.iter().all(|t| *t == Trace::default()));
}

#[test]
fn outcomes_and_uncarryable_are_not_carried() {
    let s = pack(&base(), false);
    let mut t = base_traces();
    t.insert(
        "u",
        Tr {
            uncarryable: true,
            ..tr(vec![])
        },
    );
    t.insert(
        "A",
        Tr {
            outcome: Outcome::Cancelled,
            ..tr(vec![])
        },
    );
    let (_, sum, by) = run_from(&s, t, &s);
    assert_eq!(not_carried(&by), vec!["A", "u"]);
    assert_eq!(reason(&sum, Reason::Outcome), 1);
    assert_eq!(reason(&sum, Reason::Uncarryable), 1);
}

#[test]
fn refusals() {
    let s = pack(&base(), false);
    let s2 = with(|d| d.push(D::Axiom("v", E::Sort(0))));
    let k = kompot_for(&s, base_traces());
    // K bound to another file
    let e = carry(&s2, &k, &s, 1).unwrap_err();
    assert!(
        matches!(e, susz::carry::Error::Kompot(ref e) if e.class == susz::read::Class::Binding),
        "{e}"
    );
    // S' malformed: one byte of MAIN changed, or cut short
    let mut bad = s2.clone();
    bad[16] = 0xee;
    assert!(matches!(
        carry(&s, &k, &bad, 1),
        Err(susz::carry::Error::Susz(1, _))
    ));
    assert!(matches!(
        carry(&s, &k, &s2[..s2.len() - 1], 1),
        Err(susz::carry::Error::Susz(1, _))
    ));
}

#[test]
fn parts_are_the_same_on_any_number_of_threads() {
    let s = pack(&base(), false);
    let one = parts::parts(&s, 1).unwrap();
    for t in [2, 8] {
        assert_eq!(parts::parts(&s, t).unwrap().consts, one.consts);
    }
    // compare by name
    let s2 = with(|d| set(d, "f", D::Def("f", E::Sort(1), c("A"), 5)));
    let two: Parts = parts::parts(&s2, 2).unwrap();
    assert_eq!(
        parts::compare(&one, &two, &dn("f")),
        Some([true, true, false])
    );
    assert_eq!(
        parts::compare(&one, &two, &dn("g")),
        Some([true, true, true])
    );
    assert_eq!(parts::compare(&one, &two, &dn("nope")), None);
    // the members of a block share its sig; empty value and hints
    let ci = |n: &str| one.lookup(&parts::name_hash(&dn(n))).unwrap() as usize;
    assert_eq!(one.consts[ci("I")].sig, one.consts[ci("I.rec")].sig);
    assert_eq!(one.consts[ci("I.mk")].value, [0; 16]);
    assert_eq!(one.consts[ci("A")].hints, [0; 16]);
    assert_ne!(one.consts[ci("f")].hints, [0; 16]);
}

// A theorem's value sits in a proof block (canonical packing): constants
// named there are implicit reads too.
#[test]
fn names_in_proof_blocks_are_read() {
    let mut d = base();
    d.push(D::Thm("w", E::Sort(0), app(c("u"), app(c("f"), c("A")))));
    let s = pack(&d, false);
    assert!(susz::read::File::open(&s)
        .unwrap()
        .sections
        .iter()
        .any(|x| x.id == susz::format::SEC_PROOFS));
    let mut d2 = d.clone();
    set(&mut d2, "f", D::Def("f", E::Sort(0), c("A"), 1));
    let k = kompot_for(&s, base_traces());
    let (k2, _) = carry(&s, &k, &pack(&d2, false), 1).unwrap();
    let p2 = parts::parts(&pack(&d2, false), 1).unwrap();
    let w = p2.decl_of(p2.lookup(&parts::name_hash(&dn("w"))).unwrap());
    assert_eq!(k2.outcomes[w as usize], Outcome::ToCheck);
    // unchanged f: w carries
    let (k3, _) = carry(&s, &k, &s, 1).unwrap();
    assert_eq!(k3.outcomes[w as usize], Outcome::Carried);
}

// The parts are the exact digest's encodings (spec 9.3): an axiom's sig is
// its whole declaration's node hash, a definition's value its value's.
#[test]
fn parts_are_exact_digest_hashes() {
    use susz::digest::{DeclV, Enc, Head};
    let s = pack(&base(), false);
    let p = parts::parts(&s, 1).unwrap();
    let ci = |n: &str| p.lookup(&parts::name_hash(&dn(n))).unwrap() as usize;
    let mut enc = Enc::new();
    let zero = enc.zero();
    let one = enc.succ(&zero);
    let sort1 = enc.sort(&one);
    enc.const_start(&parts::name_hash(&dn("A")), 0);
    let const_a = enc.const_end();
    assert_eq!(p.consts[ci("f")].value, const_a);
    let axiom = DeclV::Axiom {
        head: Head {
            name: parts::name_hash(&dn("A")),
            params: vec![],
            ty: sort1,
        },
        is_unsafe: false,
    };
    assert_eq!(p.consts[ci("A")].sig[..], enc.decl(&axiom)[..16]);
    // hints: regular 1
    let mut h = [0u8; 16];
    h[0] = 3;
    h[1] = 1;
    assert_eq!(p.consts[ci("f")].hints, h);
}

// Every listed read implies the sig: a read of hints alone un-carries when
// the sig changed, though the hints did not.
#[test]
fn a_hints_read_implies_the_sig() {
    let s = pack(&base(), false);
    let mut t = base_traces();
    // t names only g; it lists f's hints
    t.insert("t", tr(vec![("g", Part::Sig), ("f", Part::Hints)]));
    let s2 = with(|d| set(d, "f", D::Def("f", E::Sort(0), c("A"), 1)));
    let (_, sum, by) = run_from(&s, t, &s2);
    assert_eq!(by["t"], Outcome::ToCheck);
    // g (value), h and t (hints): all by the sig
    assert_eq!(reason(&sum, Reason::ReadChanged(Part::Sig)), 3);
    assert_eq!(reason(&sum, Reason::ReadChanged(Part::Hints)), 0);
}

// S' that a reader rejects with a declaration failure (rule P: a proof
// names a constant declared after its theorem) is refused, as is S.
#[test]
fn rule_p_failures_are_refused() {
    let mut d = base();
    d.insert(6, D::Thm("w", E::Sort(0), app(c("u"), c("A"))));
    let p = tmp("rulep.ndjson");
    std::fs::write(&p, export(&d, false)).unwrap();
    let packed = pack_to_vec(
        &p,
        &Options {
            threads: 1,
        },
    );
    let _ = std::fs::remove_file(&p);
    let Ok((bad, _)) = packed else {
        panic!("the packer refused the export; rule P needs another fixture")
    };
    let v = susz::verify(&bad);
    assert!(format!("{v:?}").contains("RuleP"), "{v:?}");
    let s = pack(&base(), false);
    let k = kompot_for(&s, base_traces());
    for t in [1, 4] {
        match carry(&s, &k, &bad, t) {
            Err(susz::carry::Error::Susz(1, e)) => {
                assert!(e.to_string().contains("not declared before"), "{e}")
            }
            r => panic!("{:?}", r.map(|x| x.1)),
        }
    }
}

/// One declaration's outcome in K' by name.
fn outcome_of(k2: &Kompot, s2: &[u8], n: &str) -> Outcome {
    let p2 = parts::parts(s2, 1).unwrap();
    let c = p2.lookup(&parts::name_hash(&dn(n))).unwrap();
    k2.outcomes[p2.decl_of(c) as usize]
}

// Fable's A1: X is rejected for naming `foo`, which S does not declare; D
// unfolds X and is accepted. A later S' declares `foo` before D: nothing
// D's trace or closure compares changed (X's value names `foo` the same),
// yet D's check can now find it. D fails closed: not carried, from S to S
// or to S'.
#[test]
fn a_name_s_does_not_declare_fails_closed() {
    let decls = vec![
        D::Axiom("A", E::Sort(1)),
        D::Def("X", E::Sort(1), app(c("foo"), c("A")), 1),
        D::Def("D", E::Sort(1), c("X"), 2),
        D::Def("E", E::Sort(1), c("X"), 2),
    ];
    let s = pack(&decls, false);
    let mut t = HashMap::new();
    t.insert(
        "X",
        Tr {
            outcome: Outcome::Rejected,
            ..tr(vec![])
        },
    );
    t.insert("D", tr(vec![("X", Part::Value)]));
    // E names X but does not unfold it: `foo` is outside its closure
    t.insert("E", tr(vec![]));
    let s2 = {
        let mut d = decls.clone();
        d.insert(1, D::Axiom("foo", E::Sort(1)));
        pack(&d, false)
    };
    for target in [&s, &s2] {
        let k = kompot_for(&s, t_clone(&t));
        let (k2, sum) = carry(&s, &k, target, 2).unwrap();
        assert_eq!(outcome_of(&k2, target, "D"), Outcome::ToCheck);
        assert_eq!(outcome_of(&k2, target, "E"), Outcome::Carried);
        assert_eq!(reason(&sum, Reason::Undeclared), 1);
        assert_eq!(reason(&sum, Reason::Outcome), 1);
    }
}

fn t_clone(t: &HashMap<&'static str, Tr>) -> HashMap<&'static str, Tr> {
    t.iter()
        .map(|(k, v)| {
            (
                *k,
                Tr {
                    reads: v.reads.clone(),
                    absent: v.absent.clone(),
                    uncarryable: v.uncarryable,
                    recheck: v.recheck,
                    outcome: v.outcome,
                },
            )
        })
        .collect()
}

// A name declared after D in S fails closed too: in D's own type, or in
// the value of a constant D unfolds.
#[test]
fn a_name_declared_after_fails_closed() {
    let decls = vec![
        D::Axiom("A", E::Sort(1)),
        D::Def("X", E::Sort(1), app(c("late"), c("A")), 1),
        D::Def("D", E::Sort(1), c("X"), 2),
        D::Axiom("E", app(c("late"), c("A"))),
        D::Def("Y", E::Sort(1), c("X"), 2),
        D::Axiom("late", E::Sort(1)),
    ];
    let s = pack(&decls, false);
    let mut t = HashMap::new();
    t.insert("D", tr(vec![("X", Part::Value)]));
    let (k2, sum, by) = run_from(&s, t, &s);
    assert_eq!(by["D"], Outcome::ToCheck);
    assert_eq!(by["E"], Outcome::ToCheck);
    // X's own value names it too; Y names X without unfolding it
    assert_eq!(by["X"], Outcome::ToCheck);
    assert_eq!(by["Y"], Outcome::Carried);
    assert_eq!(reason(&sum, Reason::Undeclared), 3);
    assert_eq!(outcome_of(&k2, &s, "late"), Outcome::Carried);
}

// The closure follows sigs: D names Y, whose type names Z. Z's sig changed
// un-carries D; Z's value changed does not (D never unfolded Z).
#[test]
fn the_closure_follows_sigs() {
    let decls = |zt: E, zv: E| {
        vec![
            D::Axiom("A", E::Sort(1)),
            D::Def("Z", zt, zv, 1),
            D::Axiom("Y", app(c("Z"), c("A"))),
            D::Axiom("D", app(c("Y"), c("A"))),
        ]
    };
    let s = pack(&decls(E::Sort(1), c("A")), false);
    let sig = pack(&decls(E::Sort(0), c("A")), false);
    let value = pack(&decls(E::Sort(1), app(c("A"), c("A"))), false);
    let (_, sum, by) = run_from(&s, HashMap::new(), &sig);
    assert_eq!(not_carried(&by), vec!["D", "Y", "Z"]);
    assert_eq!(reason(&sum, Reason::NamedChanged), 2);
    let (_, _, by) = run_from(&s, HashMap::new(), &value);
    assert_eq!(not_carried(&by), vec!["Z"]);
}

// Trace flag bit 1: never carried, not an error; written and read back.
#[test]
fn recheck_is_never_carried() {
    let s = pack(&base(), false);
    let mut t = base_traces();
    t.insert(
        "u",
        Tr {
            recheck: true,
            ..tr(vec![])
        },
    );
    let k = kompot_for(&s, t);
    let back = Kompot::read(&k.to_bytes()).unwrap();
    assert_eq!(back, k);
    let (k2, sum) = carry(&s, &k, &s, 1).unwrap();
    assert_eq!(outcome_of(&k2, &s, "u"), Outcome::ToCheck);
    assert_eq!(reason(&sum, Reason::Recheck), 1);
    assert_eq!(sum.carried + 1, sum.decls);
}

// PRODUCER's implicit built-ins: every trace reads every name of the list,
// found when declared before it (its sig in the closure), absent otherwise.
#[test]
fn implicit_builtins() {
    let decls = |nat: E| {
        vec![
            D::Axiom("A", E::Sort(1)),
            D::Axiom("Nat", nat),
            D::Axiom("D", E::Sort(1)),
            D::Axiom("E", E::Sort(1)),
        ]
    };
    let s = pack(&decls(E::Sort(1)), false);
    let mut k = kompot_for(&s, HashMap::new());
    k.producer.implicit_builtins = true;
    assert_eq!(Kompot::read(&k.to_bytes()).unwrap(), k);
    // Nat's sig changed: everything after it read it
    let s2 = pack(&decls(E::Sort(0)), false);
    let (k2, sum) = carry(&s, &k, &s2, 1).unwrap();
    for (n, o) in [
        ("A", Outcome::Carried),
        ("Nat", Outcome::ToCheck),
        ("D", Outcome::ToCheck),
        ("E", Outcome::ToCheck),
    ] {
        assert_eq!(outcome_of(&k2, &s2, n), o, "{n}");
    }
    assert_eq!(reason(&sum, Reason::NamedChanged), 2);
    // the flag off: nothing read Nat
    k.producer.implicit_builtins = false;
    let (k2, _) = carry(&s, &k, &s2, 1).unwrap();
    assert_eq!(outcome_of(&k2, &s2, "D"), Outcome::Carried);
    // `Bool` absent before E in S, declared before it in S'
    let mut d3 = decls(E::Sort(1));
    d3.insert(3, D::Axiom("Bool", E::Sort(1)));
    let s3 = pack(&d3, false);
    k.producer.implicit_builtins = true;
    let (k3, sum) = carry(&s, &k, &s3, 1).unwrap();
    assert_eq!(outcome_of(&k3, &s3, "D"), Outcome::Carried);
    assert_eq!(outcome_of(&k3, &s3, "E"), Outcome::ToCheck);
    assert_eq!(reason(&sum, Reason::AbsentPresent), 1);
}

// The flag bits a reader accepts: PRODUCER bit 0, TRACES bits 0 and 1.
#[test]
fn flag_bits_are_checked() {
    let s = pack(&base(), false);
    let k = kompot_for(&s, base_traces());
    let b = k.to_bytes();
    let r = Kompot::read(&b).unwrap();
    assert!(!r.producer.implicit_builtins);
    // PRODUCER's flags: after kernel, version, build, settings, workers
    let mut k2 = k.clone();
    k2.producer.implicit_builtins = true;
    let b2 = k2.to_bytes();
    let at = b.iter().zip(&b2).position(|(x, y)| x != y).unwrap();
    assert_eq!((b[at], b2[at]), (0, 1));
    let mut bad = b2.clone();
    bad[at] = 2;
    let e = Kompot::read(&bad).unwrap_err();
    assert_eq!(e.class, susz::read::Class::Flags, "{e}");
    // TRACES: bit 1 is recheck, bit 2 is not defined
    let mut k3 = k.clone();
    k3.traces[0].recheck = true;
    let b3 = k3.to_bytes();
    let at = b.iter().zip(&b3).position(|(x, y)| x != y).unwrap();
    assert_eq!((b[at], b3[at]), (0, 2));
    let mut bad = b3.clone();
    bad[at] = 8;
    let e = Kompot::read(&bad).unwrap_err();
    assert_eq!(e.class, susz::read::Class::Flags, "{e}");
}

// ---------------------------------------------------------------------------
// The static key (section 7.2) and the two layers (section 7.1)

/// K for S from a producer that writes no traces: every declaration
/// accepted, every record untraced.
fn untraced_for(s: &[u8]) -> Kompot {
    let mut k = kompot_for(s, HashMap::new());
    for t in &mut k.traces {
        *t = Trace {
            untraced: true,
            ..Trace::default()
        };
    }
    k
}

/// Which of `names` S' declares and K' carries, carrying `k` of `s`.
fn carried_of(
    s: &[u8],
    k: &Kompot,
    s2: &[u8],
    names: &[&'static str],
) -> (Vec<&'static str>, Summary, Kompot) {
    let (k2, sum) = carry(s, k, s2, 2).unwrap();
    assert_eq!(Kompot::read(&k2.to_bytes()).unwrap(), k2);
    let p2 = parts::parts(s2, 1).unwrap();
    let mut v: Vec<&'static str> = names
        .iter()
        .copied()
        .filter(|n| {
            p2.lookup(&parts::name_hash(&dn(n)))
                .is_some_and(|c| k2.outcomes[p2.decl_of(c) as usize] == Outcome::Carried)
        })
        .collect();
    v.sort();
    (v, sum, k2)
}

/// The static keys of a file, by declaration name.
fn keys_of(s: &[u8]) -> (Parts, susz::statickey::Keys) {
    let p = parts::parts(s, 1).unwrap();
    let n = parts::named(s, 1).unwrap();
    let k = susz::statickey::keys(&p, &n);
    (p, k)
}

fn key_of(s: &[u8], n: &str) -> Option<susz::statickey::Key> {
    let (p, k) = keys_of(s);
    let c = p.lookup(&parts::name_hash(&dn(n))).unwrap();
    k.key[p.decl_of(c) as usize]
}

#[test]
fn untraced_flag_round_trips_and_is_checked() {
    let s = pack(&base(), false);
    let k = untraced_for(&s);
    let b = k.to_bytes();
    assert_eq!(Kompot::read(&b).unwrap(), k);
    // an untraced record that lists an absence is malformed (class
    // flags); one that lists reads (the Merkle closure) is not
    let mut k2 = k.clone();
    k2.traces[0].untraced = false;
    k2.traces[0].absent = vec![0];
    let mut b2 = k2.to_bytes();
    // flip flag bit 2 on in record 0 (its first byte of TRACES' body)
    let at = find_traces_body(&b2);
    assert_eq!(b2[at], 0);
    b2[at] = 4;
    let e = Kompot::read(&b2).unwrap_err();
    assert!(e.to_string().contains("untraced"), "{e}");
    let mut k3 = k.clone();
    k3.traces[0].reads = vec![Trace::read(0, Part::Sig)];
    assert_eq!(Kompot::read(&k3.to_bytes()).unwrap(), k3);
}

/// The offset of TRACES' body (section 4 in the directory, id 4).
fn find_traces_body(b: &[u8]) -> usize {
    let tl = u32::from_le_bytes(b[b.len() - 8..b.len() - 4].try_into().unwrap()) as usize;
    let dir = b.len() - tl + 16 + 4;
    let n = (tl - 16 - 4 - 8) / 24;
    for i in 0..n {
        let e = &b[dir + 24 * i..dir + 24 * (i + 1)];
        let id = u16::from_le_bytes(e[0..2].try_into().unwrap());
        if id == 4 {
            return u64::from_le_bytes(e[8..16].try_into().unwrap()) as usize;
        }
    }
    panic!("no TRACES")
}

#[test]
fn a_producer_without_traces_carries_by_key() {
    // every record untraced: only the static key carries, and it carries
    // all definitions and theorems of an unchanged export (not the axioms
    // or the inductive block)
    let s = pack(&base(), false);
    let k = untraced_for(&s);
    let all = ["A", "I", "f", "g", "h", "k", "t", "u"];
    let (got, sum, k2) = carried_of(&s, &k, &s, &all);
    assert_eq!(got, vec!["f", "g", "h", "t"]);
    assert_eq!(sum.carried_trace, 0);
    assert_eq!(sum.carried_static, 4);
    assert_eq!(sum.static_alone, 4);
    assert_eq!(reason(&sum, Reason::Untraced), 8);
    // what the key carried is untraced in K', no reads (the trap derives
    // its Merkle closure), and carries again by key
    let allow = allow_of(&s, &k2.producer);
    for (d, (o, t)) in k2.outcomes.iter().zip(&k2.traces).enumerate() {
        if *o == Outcome::Carried {
            assert!(t.untraced && t.reads.is_empty() && t.absent.is_empty());
            assert!(!allow.reads(d as u32, t).unwrap().is_empty());
        }
    }
    let (got3, sum3, _) = carried_of(&s, &k2, &s, &all);
    assert_eq!(got3, got);
    assert_eq!(sum3.carried_static, 4);
    // a value change: f and everything whose closure holds f (g, h, t)
    let s2 = with(|d| set(d, "f", D::Def("f", E::Sort(1), c("u"), 1)));
    let (got, _, _) = carried_of(&s, &k, &s2, &all);
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn two_layers_carry_at_least_what_either_carries() {
    // g's trace is uncarryable: the trace layer does not carry it, the key
    // does; f's value changes in S'': g read it, the key sees it too
    let s = pack(&base(), false);
    let mut tr0 = base_traces();
    tr0.get_mut("g").unwrap().uncarryable = true;
    tr0.insert(
        "t",
        Tr {
            recheck: true,
            ..tr(vec![("g", Part::Sig)])
        },
    );
    let k = kompot_for(&s, tr0);
    let all = ["A", "I", "f", "g", "h", "k", "t", "u"];
    let (got, sum, k2) = carried_of(&s, &k, &s, &all);
    // t is recheck: a check a trap cannot audit, carried by neither layer
    assert_eq!(got, vec!["A", "I", "f", "g", "h", "k", "u"]);
    assert_eq!(sum.carried_static, 1);
    assert_eq!(reason(&sum, Reason::Uncarryable), 1);
    assert_eq!(reason(&sum, Reason::Recheck), 1);
    // the key carried g: untraced in K', its Merkle closure derived
    let p = parts::parts(&s, 1).unwrap();
    let d = p.decl_of(p.lookup(&parts::name_hash(&dn("g"))).unwrap());
    let t = &k2.traces[d as usize];
    assert!(t.untraced && t.reads.is_empty());
    let allow = allow_of(&s, &k2.producer);
    assert!(!allow.reads(d, t).unwrap().is_empty());
    let s2 = with(|d| set(d, "f", D::Def("f", E::Sort(1), c("u"), 1)));
    let (got, _, _) = carried_of(&s, &k, &s2, &all);
    // the trace carries h (hints only), k; the key nothing of f's
    assert_eq!(got, vec!["A", "I", "h", "k", "u"]);
}

#[test]
fn a1_a_name_declared_after_it_gives_no_key() {
    // X names `late`, declared after it: no key, not carried by either
    // layer (the trace fails closed, Reason::Undeclared)
    let d = vec![
        D::Axiom("A", E::Sort(1)),
        D::Def("X", E::Sort(1), c("late"), 1),
        D::Axiom("late", E::Sort(1)),
        D::Def("Y", E::Sort(1), c("A"), 1),
    ];
    let s = pack(&d, false);
    assert!(key_of(&s, "X").is_none());
    assert!(key_of(&s, "Y").is_some());
    let (got, sum, _) = carried_of(&s, &untraced_for(&s), &s, &["X", "Y"]);
    assert_eq!(got, vec!["Y"]);
    assert_eq!(sum.no_key, 1);
    let (got, sum, _) = carried_of(&s, &kompot_for(&s, HashMap::new()), &s, &["X", "Y"]);
    assert_eq!(got, vec!["Y"]);
    assert_eq!(reason(&sum, Reason::Undeclared), 1);
    // a name declared nowhere: the same
    let s = pack(
        &[
            D::Axiom("A", E::Sort(1)),
            D::Def("X", E::Sort(1), c("nowhere"), 1),
        ],
        false,
    );
    assert!(key_of(&s, "X").is_none());
}

#[test]
fn implied_references_of_a_nat_literal() {
    // n's value holds a literal: Nat, Nat.zero, Nat.succ are its implied
    // names. Declared nowhere in S (ABSENT); S' declares Nat before n:
    // n's key changes. A name a kernel only compares with names of held
    // terms (eagerReduce) added to S' changes nothing (McertP_Ly).
    let s = pack(
        &[
            D::Axiom("A", E::Sort(1)),
            D::Def("n", E::Sort(1), app(c("A"), E::Nat(3)), 1),
            D::Def("m", E::Sort(1), c("A"), 1),
        ],
        false,
    );
    let k = untraced_for(&s);
    let all = ["n", "m"];
    let (got, _, _) = carried_of(&s, &k, &s, &all);
    assert_eq!(got, vec!["m", "n"]);
    let (p, keys) = keys_of(&s);
    let n = p.decl_of(p.lookup(&parts::name_hash(&dn("n"))).unwrap());
    assert_eq!(keys.implied[n as usize] & 0b111, 0b111);
    assert_eq!(keys.implied[n as usize] >> 3, 0);
    let s2 = pack(
        &[
            D::Axiom("A", E::Sort(1)),
            D::Ind("Nat"),
            D::Def("n", E::Sort(1), app(c("A"), E::Nat(3)), 1),
            D::Def("m", E::Sort(1), c("A"), 1),
        ],
        false,
    );
    let (got, _, _) = carried_of(&s, &k, &s2, &all);
    assert_eq!(got, vec!["m"]);
    // declared after n in S': n has no key there
    let s3 = pack(
        &[
            D::Axiom("A", E::Sort(1)),
            D::Def("n", E::Sort(1), app(c("A"), E::Nat(3)), 1),
            D::Ind("Nat"),
            D::Def("m", E::Sort(1), c("A"), 1),
        ],
        false,
    );
    assert!(key_of(&s3, "n").is_none());
    let (got, _, _) = carried_of(&s, &k, &s3, &all);
    assert_eq!(got, vec!["m"]);
    // eagerReduce added first: held-only, no implied reference
    let s4 = pack(
        &[
            D::Axiom("eagerReduce", E::Sort(1)),
            D::Axiom("A", E::Sort(1)),
            D::Def("n", E::Sort(1), app(c("A"), E::Nat(3)), 1),
            D::Def("m", E::Sort(1), c("A"), 1),
        ],
        false,
    );
    let (got, _, _) = carried_of(&s, &k, &s4, &all);
    assert_eq!(got, vec!["m", "n"]);
}

#[test]
fn implied_references_of_a_string_literal() {
    // a String literal implies Char.ofNat (and the Nat set): declaring it
    // before changes the key
    let s = pack(
        &[
            D::Axiom("A", E::Sort(1)),
            D::Def("w", E::Sort(1), app(c("A"), E::Str("hi")), 1),
        ],
        false,
    );
    let (p, keys) = keys_of(&s);
    let w = p.decl_of(p.lookup(&parts::name_hash(&dn("w"))).unwrap());
    assert_eq!(keys.implied[w as usize], 0b111_1100_0011_1111_1111);
    let k = untraced_for(&s);
    let s2 = pack(
        &[
            D::Axiom("A", E::Sort(1)),
            D::Axiom("Char.ofNat", E::Sort(1)),
            D::Def("w", E::Sort(1), app(c("A"), E::Str("hi")), 1),
        ],
        false,
    );
    let (got, _, _) = carried_of(&s, &k, &s2, &["w"]);
    assert!(got.is_empty());
    let (got, _, _) = carried_of(&s, &k, &s, &["w"]);
    assert_eq!(got, vec!["w"]);
}

#[test]
fn a_nat_operation_implies_bool() {
    // b names Nat.beq, a decision: Bool, Bool.true, Bool.false are
    // implied; S' declares Bool before b
    let base = |bool_first: bool| {
        let mut d = vec![
            D::Axiom("A", E::Sort(1)),
            D::Def("Nat.beq", E::Sort(1), c("A"), 1),
            D::Def("b", E::Sort(1), c("Nat.beq"), 2),
        ];
        if bool_first {
            d.insert(0, D::Ind("Bool"));
        }
        pack(&d, false)
    };
    let s = base(false);
    let (p, keys) = keys_of(&s);
    let b = p.decl_of(p.lookup(&parts::name_hash(&dn("b"))).unwrap());
    assert_eq!(keys.implied[b as usize], 0b1_1100_0000_0111);
    let k = untraced_for(&s);
    let (got, _, _) = carried_of(&s, &k, &s, &["b", "Nat.beq"]);
    assert_eq!(got, vec!["Nat.beq", "b"]);
    // Nat.beq names no Nat operation: unchanged
    let (got, _, _) = carried_of(&s, &k, &base(true), &["b", "Nat.beq"]);
    assert_eq!(got, vec!["Nat.beq"]);
    // an operation (Nat.add) implies the Nat names only: Bool declared
    // after it changes nothing
    let ops = |bool_at: usize| {
        let mut d = vec![
            D::Axiom("A", E::Sort(1)),
            D::Def("Nat.add", E::Sort(1), c("A"), 1),
            D::Def("b", E::Sort(1), c("Nat.add"), 2),
        ];
        d.insert(bool_at, D::Ind("Bool"));
        pack(&d, false)
    };
    let (p, keys) = keys_of(&ops(3));
    let b = p.decl_of(p.lookup(&parts::name_hash(&dn("b"))).unwrap());
    assert_eq!(keys.implied[b as usize], 0b111);
    let s = ops(3);
    let (got, _, _) = carried_of(&s, &untraced_for(&s), &ops(1), &["b"]);
    assert_eq!(got, vec!["b"]);
}

#[test]
fn an_opaque_is_named_by_its_sig_key() {
    // d names opaque o: o's value changes, d still carries by key (no
    // kernel unfolds an opaque); o itself does not
    let mk = |v: &'static str| {
        pack(
            &[
                D::Axiom("A", E::Sort(1)),
                D::Axiom("B", E::Sort(1)),
                D::Opaque("o", E::Sort(1), c(v)),
                D::Def("d", E::Sort(1), c("o"), 1),
            ],
            false,
        )
    };
    let (s, s2) = (mk("A"), mk("B"));
    let (got, _, _) = carried_of(&s, &untraced_for(&s), &s2, &["o", "d"]);
    assert_eq!(got, vec!["d"]);
    assert_ne!(key_of(&s, "o"), key_of(&s2, "o"));
    assert_eq!(key_of(&s, "d"), key_of(&s2, "d"));
    // its type changing does uncarry d
    let s3 = pack(
        &[
            D::Axiom("A", E::Sort(1)),
            D::Axiom("B", E::Sort(1)),
            D::Opaque("o", E::Sort(0), c("A")),
            D::Def("d", E::Sort(1), c("o"), 1),
        ],
        false,
    );
    let (got, _, _) = carried_of(&s, &untraced_for(&s), &s3, &["o", "d"]);
    assert!(got.is_empty());
}

#[test]
fn a_theorem_is_named_whole() {
    // d names theorem p: p's proof changes, d does not carry by key (a
    // kernel may unfold a theorem)
    let mk = |v: &'static str| {
        pack(
            &[
                D::Axiom("A", E::Sort(0)),
                D::Axiom("a", c("A")),
                D::Axiom("b", c("A")),
                D::Thm("p", c("A"), c(v)),
                D::Def("d", E::Sort(1), c("p"), 1),
            ],
            false,
        )
    };
    let (s, s2) = (mk("a"), mk("b"));
    let (got, _, _) = carried_of(&s, &untraced_for(&s), &s2, &["p", "d"]);
    assert!(got.is_empty(), "{got:?}");
    assert_ne!(key_of(&s, "d"), key_of(&s2, "d"));
}

#[test]
fn the_static_key_reads_a_different_flavour_as_nothing() {
    // with FLAGS in one file and not the other, neither layer carries
    let s = pack(&base(), false);
    let s2 = pack(&base(), true);
    let (got, sum, _) = carried_of(&s, &untraced_for(&s), &s2, &["f", "g"]);
    assert!(got.is_empty());
    assert_eq!(sum.static_alone, 0);
}

// ---------------------------------------------------------------------------
// Review fixes of draft 10: the producer's built-ins, the new trigger rows,
// the absent side of the table, the Merkle closure for the trap, pins

/// Which of `names` K' carries, carrying `k` of `s` with the static key
/// alone.
fn carried_static(
    s: &[u8],
    k: &Kompot,
    s2: &[u8],
    names: &[&'static str],
) -> (Vec<&'static str>, Summary, Kompot) {
    let o = susz::carry::Options {
        threads: 2,
        traces: false,
        ..Default::default()
    };
    let (k2, sum) = susz::carry::carry_opts(s, k, s2, &o).unwrap();
    let p2 = parts::parts(s2, 1).unwrap();
    let mut v: Vec<&'static str> = names
        .iter()
        .copied()
        .filter(|n| {
            p2.lookup(&parts::name_hash(&dn(n)))
                .is_some_and(|c| k2.outcomes[p2.decl_of(c) as usize] == Outcome::Carried)
        })
        .collect();
    v.sort();
    (v, sum, k2)
}

#[test]
fn a_producer_with_an_unknown_builtin_gets_no_static_layer() {
    // the static key knows what Gruszka and Pestka make up; a producer
    // that lists another built-in may make up a name it does not know
    let s = pack(&base(), false);
    let mut k = untraced_for(&s);
    let all = ["f", "g", "h", "t"];
    let (got, sum, _) = carried_of(&s, &k, &s, &all);
    assert_eq!(got.len(), 4);
    assert!(sum.static_refused.is_none());
    k.producer.builtins.push(dn("Foo.bar"));
    let (got, sum, _) = carried_of(&s, &k, &s, &all);
    assert!(got.is_empty(), "{got:?}");
    assert_eq!(sum.static_refused, Some(dn("Foo.bar")));
    assert_eq!(sum.static_alone, 0);
    // every name of section 3.1's list is known
    let mut k = untraced_for(&s);
    k.producer.builtins = kompot::IMPLICIT_BUILTINS.iter().map(|n| name(n)).collect();
    let (got, _, _) = carried_of(&s, &k, &s, &all);
    assert_eq!(got.len(), 4);
}

#[test]
fn a_held_nat_constructor_implies_the_nat_names() {
    // z names Nat.zero (an axiom here, Nat declared nowhere): a kernel
    // makes it a literal, whose type is Nat. S' declares Nat before z.
    let mk = |nat: bool| {
        let mut d = vec![
            D::Axiom("A", E::Sort(1)),
            D::Axiom("Nat.zero", c("A")),
            D::Def("z", E::Sort(1), app(c("A"), c("Nat.zero")), 1),
        ];
        if nat {
            d.insert(1, D::Axiom("Nat", E::Sort(1)));
        }
        pack(&d, false)
    };
    let s = mk(false);
    let (p, keys) = keys_of(&s);
    let z = p.decl_of(p.lookup(&parts::name_hash(&dn("z"))).unwrap());
    assert_eq!(keys.implied[z as usize], 0b111);
    let k = untraced_for(&s);
    assert_eq!(carried_of(&s, &k, &s, &["z"]).0, vec!["z"]);
    assert!(carried_of(&s, &k, &mk(true), &["z"]).0.is_empty());
}

#[test]
fn a_held_string_of_list_implies_the_string_names() {
    // w names String.ofList: compared with a literal it is made one.
    // S' declares Char.ofNat (absent in S) before w.
    let mk = |ch: bool| {
        let mut d = vec![
            D::Axiom("A", E::Sort(1)),
            D::Axiom("String.ofList", c("A")),
            D::Def("w", E::Sort(1), app(c("A"), c("String.ofList")), 1),
        ];
        if ch {
            d.insert(1, D::Axiom("Char.ofNat", E::Sort(1)));
        }
        pack(&d, false)
    };
    let s = mk(false);
    let (p, keys) = keys_of(&s);
    let w = p.decl_of(p.lookup(&parts::name_hash(&dn("w"))).unwrap());
    assert_eq!(keys.implied[w as usize], 0b111_1100_0011_1111_1111);
    let k = untraced_for(&s);
    assert_eq!(carried_of(&s, &k, &s, &["w"]).0, vec!["w"]);
    assert!(carried_of(&s, &k, &mk(true), &["w"]).0.is_empty());
}

#[test]
fn the_absent_side_of_the_table() {
    // files without Nat, Bool, String or Eq: each implied name ABSENT in
    // S; S' declares it before the trigger, and the key changes
    let k_of = |d: &[D]| {
        let s = pack(d, false);
        let k = untraced_for(&s);
        (s, k)
    };
    // Nat: a literal
    let lit = |pre: Vec<D>| {
        let mut d = pre;
        d.extend([
            D::Axiom("A", E::Sort(1)),
            D::Def("n", E::Sort(1), app(c("A"), E::Nat(1)), 1),
        ]);
        pack(&d, false)
    };
    let (s, k) = k_of(&[
        D::Axiom("A", E::Sort(1)),
        D::Def("n", E::Sort(1), app(c("A"), E::Nat(1)), 1),
    ]);
    assert_eq!(carried_of(&s, &k, &lit(vec![]), &["n"]).0, vec!["n"]);
    assert!(
        carried_of(&s, &k, &lit(vec![D::Axiom("Nat", E::Sort(1))]), &["n"])
            .0
            .is_empty()
    );
    assert!(
        carried_of(&s, &k, &lit(vec![D::Axiom("Nat.succ", E::Sort(1))]), &["n"])
            .0
            .is_empty()
    );
    // Bool: a Nat decision
    let dec = |pre: Vec<D>| {
        let mut d = pre;
        d.extend([
            D::Axiom("A", E::Sort(1)),
            D::Axiom("Nat.ble", E::Sort(1)),
            D::Def("b", E::Sort(1), app(c("A"), c("Nat.ble")), 1),
        ]);
        pack(&d, false)
    };
    let s = dec(vec![]);
    let k = untraced_for(&s);
    assert_eq!(carried_of(&s, &k, &s, &["b"]).0, vec!["b"]);
    for b in ["Bool", "Bool.true", "Bool.false"] {
        assert!(
            carried_of(&s, &k, &dec(vec![D::Axiom(b, E::Sort(1))]), &["b"])
                .0
                .is_empty(),
            "{b}"
        );
    }
    // String: a String literal
    let st = |pre: Vec<D>| {
        let mut d = pre;
        d.extend([
            D::Axiom("A", E::Sort(1)),
            D::Def("w", E::Sort(1), app(c("A"), E::Str("x")), 1),
        ]);
        pack(&d, false)
    };
    let s = st(vec![]);
    let k = untraced_for(&s);
    assert_eq!(carried_of(&s, &k, &s, &["w"]).0, vec!["w"]);
    for n in [
        "String",
        "String.ofList",
        "List",
        "List.nil",
        "List.cons",
        "Char",
        "Nat",
        "ByteArray",
        "Array.mk",
        "UInt8.ofNat",
    ] {
        assert!(
            carried_of(&s, &k, &st(vec![D::Axiom(n, E::Sort(1))]), &["w"])
                .0
                .is_empty(),
            "{n}"
        );
    }
    // Eq: a quotient declaration, named by d (never carried itself)
    let q = |pre: Vec<D>| {
        let mut d = pre;
        d.extend([
            D::Axiom("A", E::Sort(1)),
            D::Quot("Quot", E::Sort(1)),
            D::Def("d", E::Sort(1), app(c("A"), c("Quot")), 1),
        ]);
        pack(&d, false)
    };
    let s = q(vec![]);
    let (p, keys) = keys_of(&s);
    let qd = p.decl_of(p.lookup(&parts::name_hash(&dn("Quot"))).unwrap());
    assert_eq!(keys.implied[qd as usize], 0b10_0000_0000_0000);
    let k = untraced_for(&s);
    assert_eq!(carried_of(&s, &k, &s, &["d", "Quot"]).0, vec!["d"]);
    assert!(
        carried_of(&s, &k, &q(vec![D::Axiom("Eq", E::Sort(1))]), &["d"])
            .0
            .is_empty()
    );
    // Eq declared after the quotient in S': the quotient has no key there,
    // nor has d (order fails closed)
    let mut late = vec![
        D::Axiom("A", E::Sort(1)),
        D::Quot("Quot", E::Sort(1)),
        D::Def("d", E::Sort(1), app(c("A"), c("Quot")), 1),
    ];
    late.push(D::Axiom("Eq", E::Sort(1)));
    let s3 = pack(&late, false);
    assert!(key_of(&s3, "Quot").is_none());
    assert!(carried_of(&s, &k, &s3, &["d"]).0.is_empty());
}

#[test]
fn a_declaration_carried_by_its_key_allows_its_merkle_closure() {
    // t's key reaches g (value: f, I.mk), f (value: A), I, A: its
    // allow-list holds their sigs, and the values and hints of the
    // definitions and of t; d names opaque o: o's sig, not its value. K'
    // lists none of it: the reader of the sample derives it
    let s = pack(&base(), false);
    let k = untraced_for(&s);
    let (_, sum, k2) = carried_static(&s, &k, &s, &["t"]);
    assert_eq!(sum.listed_reads, 0);
    let p = parts::parts(&s, 1).unwrap();
    let ci = |n: &str| p.lookup(&parts::name_hash(&dn(n))).unwrap();
    let t = p.decl_of(ci("t")) as usize;
    let tr = &k2.traces[t];
    assert!(tr.untraced && tr.reads.is_empty());
    let allow = allow_of(&s, &k2.producer).reads(t as u32, tr).unwrap();
    let has = |n: &str, part: Part| allow.binary_search(&Trace::read(ci(n), part)).is_ok();
    for n in ["g", "f", "I", "A"] {
        assert!(has(n, Part::Sig), "{n}");
    }
    for n in ["g", "f", "t"] {
        assert!(has(n, Part::Value) && has(n, Part::Hints), "{n}");
    }
    assert!(!has("t", Part::Sig));
    for n in ["h", "k", "u"] {
        assert!(!has(n, Part::Sig), "{n}");
    }
    // an axiom's or an inductive's value and hints (empty) are listed too:
    // a kernel may open them
    assert!(has("A", Part::Value) && has("I", Part::Value) && has("I.rec", Part::Value));
    let s = pack(
        &[
            D::Axiom("A", E::Sort(1)),
            D::Axiom("B", E::Sort(1)),
            D::Opaque("o", E::Sort(1), c("B")),
            D::Def("d", E::Sort(1), c("o"), 1),
        ],
        false,
    );
    let (_, _, k2) = carried_static(&s, &untraced_for(&s), &s, &["d"]);
    let p = parts::parts(&s, 1).unwrap();
    let ci = |n: &str| p.lookup(&parts::name_hash(&dn(n))).unwrap();
    let d = p.decl_of(ci("d"));
    let allow = allow_of(&s, &k2.producer).reads(d, &k2.traces[d as usize]).unwrap();
    let has = |n: &str, part: Part| allow.binary_search(&Trace::read(ci(n), part)).is_ok();
    assert!(has("o", Part::Sig));
    assert!(!has("o", Part::Value));
    assert!(!has("B", Part::Sig));
    // carried again: by the key, with the same closure
    let (_, _, k3) = carried_static(&s, &k2, &s, &["d"]);
    assert_eq!(k3.traces, k2.traces);
}

#[test]
fn a_pin_sees_a_file_changed_or_replaced() {
    use susz::kompot::Pin;
    let p = tmp("pinned");
    std::fs::write(&p, b"Susz bytes").unwrap();
    let pin = Pin::open(&p).unwrap();
    assert_eq!(pin.sha256, sha256(b"Susz bytes"));
    assert!(pin.verify().is_ok());
    // the same bytes written again in place: the times change
    std::thread::sleep(std::time::Duration::from_millis(20));
    std::fs::write(&p, b"Susz bytes").unwrap();
    assert!(pin.verify().is_err());
    // another file renamed over the path
    let pin = Pin::open(&p).unwrap();
    let q = tmp("other");
    std::fs::write(&q, b"Susz bytes").unwrap();
    std::fs::rename(&q, &p).unwrap();
    assert!(pin.verify().is_err());
    // renamed away and back: the change time moves
    let pin = Pin::open(&p).unwrap();
    std::thread::sleep(std::time::Duration::from_millis(20));
    std::fs::rename(&p, &q).unwrap();
    std::fs::rename(&q, &p).unwrap();
    assert!(pin.verify().is_err());
    let _ = std::fs::remove_file(&p);
}

#[cfg(unix)]
#[test]
fn a_pin_reads_its_own_file_through_a_symlink_switched_away_and_back() {
    use susz::kompot::Pin;
    let a = tmp("aba-a");
    let b = tmp("aba-b");
    let l = tmp("aba-link");
    std::fs::write(&a, b"file A").unwrap();
    std::fs::write(&b, b"file B").unwrap();
    let _ = std::fs::remove_file(&l);
    std::os::unix::fs::symlink(&a, &l).unwrap();
    let pin = Pin::open(&l).unwrap();
    let fd = pin.fd_path().unwrap();
    // the link moved to B: the path reads B, the pinned file still A
    std::fs::remove_file(&l).unwrap();
    std::os::unix::fs::symlink(&b, &l).unwrap();
    // read at offsets: on macOS every open of /dev/fd/N shares the pinned
    // descriptor's offset
    let at = |p: &str| {
        use std::os::unix::fs::FileExt;
        let mut b = vec![0u8; 16];
        let n = std::fs::File::open(p).unwrap().read_at(&mut b, 0).unwrap();
        b.truncate(n);
        b
    };
    assert_eq!(std::fs::read(&l).unwrap(), b"file B");
    assert_eq!(at(&fd), b"file A");
    // opened again on another thread, as a runtime reading by path does
    let fd2 = fd.clone();
    let t = std::thread::spawn(move || at(&fd2));
    assert_eq!(t.join().unwrap(), b"file A");
    // and back to A: the pin holds (A never changed), and what was read
    // through the pin was A all along
    std::fs::remove_file(&l).unwrap();
    std::os::unix::fs::symlink(&a, &l).unwrap();
    assert!(pin.verify().is_ok());
    for f in [&a, &b, &l] {
        let _ = std::fs::remove_file(f);
    }
}

#[test]
fn the_executable_pinned_is_the_one_running() {
    let pin = susz::kompot::pin_executable().unwrap();
    let exe = std::env::current_exe().unwrap();
    assert_eq!(pin.sha256, susz::kompot::sha256_file(&exe).unwrap());
    assert!(pin.verify().is_ok());
}

/// An export big enough for every parallel path of `carry` (expressions
/// hashed by depth, keys by height, levels shared out among threads): `n`
/// definitions, each naming `A` and the one an eighth of its index down,
/// in a value deep enough for several depths; `changed` takes another
/// value in S' (so that some do not carry).
fn wide(n: usize, changed: usize) -> Vec<D> {
    let name = |i: usize| -> &'static str { Box::leak(format!("w{i}").into_boxed_str()) };
    let mut d = vec![D::Axiom("A", E::Sort(1)), D::Ind("I")];
    for i in 0..n {
        let below = if i == 0 { c("A") } else { c(name(i / 8)) };
        let k = if i == changed { 1_000_000 } else { i as u64 };
        let v = app(app(app(below, E::Nat(k)), c("A")), c("I.mk"));
        d.push(D::Def(name(i), E::Sort(1), v, 1));
    }
    d
}

#[test]
fn carry_is_the_same_on_one_thread_and_on_four() {
    let (s, s2) = (
        pack(&wide(6000, usize::MAX), false),
        pack(&wide(6000, 77), false),
    );
    for (x, threads) in [(&s, 4), (&s2, 3)] {
        let (p1, pn) = (
            parts::parts(x, 1).unwrap(),
            parts::parts(x, threads).unwrap(),
        );
        assert_eq!(p1.consts, pn.consts);
        assert_eq!(p1.decl_start, pn.decl_start);
        let (n1, nn) = (
            parts::named(x, 1).unwrap(),
            parts::named(x, threads).unwrap(),
        );
        let (k1, kn) = (
            susz::statickey::keys_threads(&p1, &n1, 1),
            susz::statickey::keys_threads(&pn, &nn, threads),
        );
        assert_eq!(k1.key, kn.key);
        assert_eq!(k1.sig_key, kn.sig_key);
        // keys are the same whatever the segments of the heights: small
        // ones cross many segment boundaries in 6000 declarations
        for seg in [512, 1000] {
            let ks = susz::statickey::keys_in(&pn, &nn, threads, seg);
            assert_eq!(k1.key, ks.key, "segments of {seg}");
            assert_eq!(k1.sig_key, ks.sig_key, "segments of {seg}");
        }
        assert!(k1.key.iter().filter(|k| k.is_some()).count() > 6000);
    }
    // K for S: every seventh declaration uncarryable (the static key may
    // carry it), every eleventh with a listed read of its value's first
    // name (the closure)
    let mut k = kompot_for(&s, HashMap::new());
    for (d, t) in k.traces.iter_mut().enumerate() {
        t.uncarryable = d % 7 == 3;
        if d % 11 == 5 {
            t.reads = vec![Trace::read(0, Part::Sig)];
        }
    }
    let (a, sa) = carry(&s, &k, &s2, 1).unwrap();
    let (b, sb) = carry(&s, &k, &s2, 4).unwrap();
    assert_eq!(a.to_bytes(), b.to_bytes());
    let counts = |x: &Summary| {
        (
            (
                x.decls,
                x.carried,
                x.by_reason,
                x.carried_trace,
                x.carried_static,
            ),
            (x.static_alone, x.no_key, x.decls_new, x.to_check, x.fresh),
            x.listed_reads,
        )
    };
    assert_eq!(counts(&sa), counts(&sb));
    // both layers and both outcomes were used
    assert!(sa.carried_trace > 0 && sa.carried_static > 0);
    assert!(sa.to_check > 0);
    // the allow-lists of every carried declaration are the same on one
    // thread and on four, each derived cold (a fresh Allow, nothing
    // walked yet), and some untraced declaration's Merkle closure is not
    // empty
    let ds: Vec<u32> = (0..a.outcomes.len() as u32)
        .filter(|&d| a.outcomes[d as usize] == Outcome::Carried)
        .collect();
    let one = allow_of(&s2, &a.producer).reads_all(&ds, |d| &a.traces[d as usize], 1).unwrap();
    let four = allow_of(&s2, &a.producer).reads_all(&ds, |d| &a.traces[d as usize], 4).unwrap();
    assert_eq!(one, four);
    assert!(ds
        .iter()
        .zip(&one)
        .any(|(&d, r)| a.traces[d as usize].untraced && !r.is_empty()));
}
