mod common;

use susz::digest::{self, View};
use susz::format::{SEC_MAIN, SEC_NONDEP, SEC_PROOFS};
use susz::pack::{pack_to_vec, Options, Packer};
use susz::read::{decode, Class, Event, Expr, File, Stop, Visit};
use susz::{index, parts, slice, unpack};

const META: &str = r#"{"format":{"version":"3.2.0"}}"#;
const LET: &str = r#"{"ie":1,"letE":{"body":0,"name":0,"nondep":true,"type":0,"value":0}}"#;

fn pack(s: &str) -> Vec<u8> {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let path = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "nondep-{}-{}.ndjson",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::write(&path, s).unwrap();
    let pack = |threads| pack_to_vec(path.to_str().unwrap(), &Options { threads }).unwrap();
    let (b, stats) = pack(4);
    assert!(stats.parallel);
    assert_eq!(b, pack(1).0);
    common::same_events(&b).unwrap();
    common::same_outcomes(&b).unwrap();
    index::verify_index(&File::open(&b).unwrap()).unwrap();
    for view in [View::Exact, View::Kernel] {
        let nd = digest::ndjson_view(s.as_bytes(), view, false, &mut |_| Ok(())).unwrap();
        assert_eq!(nd.digest, hash(&b, view));
    }
    b
}

fn hash(b: &[u8], view: View) -> digest::Hash {
    digest::susz_view(b, view, false, &mut |_| Ok(()))
        .unwrap()
        .digest
}

fn unpack(b: &[u8]) -> String {
    let mut v = Vec::new();
    unpack::unpack(b, &mut v).unwrap();
    String::from_utf8(v).unwrap()
}

#[test]
fn let_tags_and_record_api() {
    let txt = format!("{{\"meta\":{META}}}\n{{\"ie\":0,\"sort\":0}}\n{LET}\n");
    let new = pack(&txt);
    let old = pack(&txt.replace("true", "false"));
    let reordered = txt.replace(
        LET,
        r#"{"letE":{"name":0,"body":0,"value":0,"type":0,"nondep":true},"ie":1}"#,
    );
    assert_eq!(new, pack(&reordered));
    assert_eq!(unpack(&new), txt);
    assert_eq!(new.len(), old.len() + 24);
    for (flag, bytes) in [(true, &new), (false, &old)] {
        let f = File::open(bytes).unwrap();
        assert_eq!(
            f.section(SEC_NONDEP).map(|s| (s.flags, s.length)),
            flag.then_some((1, 0))
        );
        assert_eq!(
            f.body(f.section(SEC_MAIN).unwrap()),
            &[8, 0, if flag { 21 } else { 13 }, 0, 1, 1, 1]
        );
        assert!(
            matches!(f.main().nth(1).unwrap().unwrap(), Event::Expr { expr: Expr::Let(_,_,_,_,x), .. } if x == flag)
        );
        let mut p = Packer::new();
        p.meta(META).unwrap();
        p.sort(0, 0).unwrap();
        if flag {
            p.let_e_with_nondep(1, 0, 0, 0, 0, true).unwrap()
        } else {
            p.let_e(1, 0, 0, 0, 0).unwrap()
        }
        assert_eq!(p.to_vec(&Options::default()).unwrap().0, *bytes);
    }
}

#[test]
fn proof_only_and_default_visitor() {
    struct Legacy;
    impl Visit<'_> for Legacy {
        type Error = ();
        fn expr(&mut self, _: u32, _: &Expr<'_>) -> Result<(), ()> {
            panic!("decline before MAIN");
        }
    }
    let text = format!(
        r#"{{"meta":{META}}}
{{"in":1,"str":{{"pre":0,"str":"P"}}}}
{{"ie":0,"sort":0}}
{LET}
{{"thm":{{"all":[1],"levelParams":[],"name":1,"type":0,"value":1}}}}
"#
    );
    let b = pack(&text);
    let f = File::open(&b).unwrap();
    assert_eq!(f.body(f.section(SEC_PROOFS).unwrap())[0], 21);
    assert!(
        matches!(decode(&f,&mut Legacy), Err(Stop::File(e)) if e.class == Class::MustUnderstand)
    );
    assert_eq!(unpack(&b), text);
    assert_eq!(
        slice::slice_to_vec(
            &b,
            &slice::SliceOptions {
                roots: vec!["P".into()],
                ..Default::default()
            }
        )
        .unwrap()
        .0,
        b
    );
    let old = pack(&text.replace("true", "false"));
    for view in [View::Exact, View::Kernel] {
        assert_ne!(hash(&b, view), hash(&old, view));
    }
    assert_ne!(
        parts::parts(&old, 1).unwrap().consts[0].value,
        parts::parts(&b, 4).unwrap().consts[0].value
    );
}

// Structural exports only. The kernel digest has always conflated binder
// annotations. A nested occurrence makes that comparison unsafe for carry.
#[test]
fn nested_constructor_parts_distinguish_all_three_fields() {
    let text = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"T"}}
{"in":2,"str":{"pre":1,"str":"mk"}}
{"in":3,"str":{"pre":0,"str":"List"}}
{"ie":0,"sort":0}
{"ie":1,"const":{"name":1,"us":[]}}
{"ie":2,"const":{"name":3,"us":[]}}
{"ie":3,"letE":{"body":1,"name":0,"nondep":false,"type":0,"value":0}}
{"ie":4,"forallE":{"binderInfo":"implicit","body":3,"name":0,"type":0}}
{"ie":5,"app":{"fn":2,"arg":4}}
{"ie":6,"forallE":{"binderInfo":"default","body":1,"name":0,"type":5}}
{"inductive":{"types":[{"all":[1],"ctors":[2],"isRec":true,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":1,"numParams":0,"type":0}],"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":2,"numFields":1,"numParams":0,"type":6}],"recs":[]}}
"#;
    let base = pack(text);
    for (s, kernel_same) in [
        (text.replace("implicit", "default"), true),
        (
            text.replace(r#""body":3,"name":0"#, r#""body":3,"name":1"#),
            true,
        ),
        (text.replace(r#""nondep":false"#, r#""nondep":true"#), false),
    ] {
        let b = pack(&s);
        assert_ne!(hash(&base, View::Exact), hash(&b, View::Exact));
        assert_eq!(
            hash(&base, View::Kernel) == hash(&b, View::Kernel),
            kernel_same
        );
        let before = parts::parts(&base, 1).unwrap();
        let after = parts::parts(&b, 4).unwrap();
        for (x, y) in before.consts.iter().zip(&after.consts) {
            assert_ne!(x.sig, y.sig);
        }
    }
}
