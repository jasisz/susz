// These fixtures exercise the export's structure, without type checking.
mod common;

use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use susz::axioms::{axioms, AxiomsOptions};
use susz::digest::{self, Enc, View};
use susz::format::{SEC_BYTE_ARRAY, SEC_MAIN, SEC_PROOFS};
use susz::pack::{pack_to_vec, Fault, Options, Packer};
use susz::read::{
    decode, Block, BlockRef, Class, Event, Expr, File, Outcome, Place, Ref, Stop, Visit,
};
use susz::slice::{slice_to_vec, SliceOptions};
use susz::{index, parts, statickey, verify};

const META: &str = r#"{"format":{"version":"3.2.0"}}"#;

fn ndjson(records: &str) -> String {
    format!("{{\"meta\":{META}}}\n{records}\n")
}

fn input(text: &str) -> String {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let path = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("byte-array-{}-{id}.ndjson", std::process::id()));
    std::fs::write(&path, text).unwrap();
    path.to_str().unwrap().to_owned()
}

fn pack(text: &str) -> Vec<u8> {
    let path = input(text);
    let (b, _) = pack_to_vec(&path, &Options { threads: 1 }).unwrap();
    let (other, stats) = pack_to_vec(&path, &Options { threads: 4 }).unwrap();
    assert!(stats.parallel, "dense ids must exercise the worker merge");
    assert_eq!(b, other);
    assert!(matches!(verify(&b), Outcome::Accepted(_)));
    common::same_outcomes(&b).unwrap();
    common::same_events(&b).unwrap();
    index::verify_index(&File::open(&b).unwrap()).unwrap();
    for view in [View::Exact, View::Kernel] {
        let nd = digest::ndjson_view(text.as_bytes(), view, false, &mut |_| Ok(())).unwrap();
        let bin = digest::susz_view(&b, view, false, &mut |_| Ok(())).unwrap();
        assert_eq!(nd.digest, bin.digest);
    }
    b
}

fn unpack(b: &[u8]) -> String {
    let mut out = vec![];
    susz::unpack::unpack(b, &mut out).unwrap();
    String::from_utf8(out).unwrap()
}

fn slice(b: &[u8], root: &str) -> Vec<u8> {
    slice_to_vec(
        b,
        &SliceOptions {
            roots: vec![root.into()],
            threads: 2,
            ..Default::default()
        },
    )
    .unwrap()
    .0
}

#[test]
fn raw_bytes_and_length_edges() {
    for (n, prefix) in [
        (0, &[0][..]),
        (127, &[127]),
        (128, &[128, 1]),
        (16383, &[255, 127]),
        (16384, &[128, 128, 1]),
        (262144, &[128, 128, 16]), // hex line longer than a read chunk
    ] {
        let hex = "ff00".repeat(n / 2) + if n % 2 == 0 { "" } else { "00" };
        let mut raw = vec![0; n];
        for pair in raw.chunks_exact_mut(2) {
            pair[0] = 255;
        }
        let text = ndjson(&format!(r#"{{"byteArrayVal":"{hex}","ie":0}}"#));
        let b = pack(&text);
        let f = File::open(&b).unwrap();
        assert_eq!(f.sections[0].id, 8);
        assert_eq!((f.sections[0].flags, f.sections[0].length), (1, 0));
        let main = f.body(f.section(SEC_MAIN).unwrap());
        assert_eq!(main, [&[20][..], prefix, &raw].concat());
        assert!(matches!(f.main().next().unwrap().unwrap(),
            Event::Expr { id: 0, expr: Expr::ByteArray(bytes) } if bytes == raw));
        assert_eq!(unpack(&b), text);
        let mut p = Packer::new();
        p.meta(META).unwrap();
        p.byte_array_lit(0, &raw).unwrap();
        assert_eq!(p.to_vec(&Options::default()).unwrap().0, b);
    }
}

#[test]
fn lowercase_hex_after_json_unescaping() {
    let canonical = ndjson(r#"{"byteArrayVal":"00abff","ie":0}"#);
    for line in [
        r#"{"ie":0,"byteArrayVal":"00abff"}"#,
        r#"{"byteArrayVal":"\u0030\u0030\u0061bff","ie":0}"#,
        r#"{ "ie" : 0, "byteArrayVal": "00abff" }"#,
    ] {
        assert_eq!(unpack(&pack(&ndjson(line))), canonical);
    }
    for value in [
        r#""Ff""#,
        r#""fF""#,
        r#""\u0041a""#,
        r#""0""#,
        r#""001""#,
        r#""g1""#,
        r#""0xff""#,
        r#"" f""#,
        r#""é""#,
        "0",
        "null",
        "[]",
    ] {
        let text = ndjson(&format!(r#"{{"byteArrayVal":{value},"ie":0}}"#));
        let path = input(&text);
        for threads in [1, 4] {
            let e = pack_to_vec(&path, &Options { threads }).unwrap_err();
            assert_eq!(e.fault, Fault::Invalid, "{value}");
        }
        for view in [View::Exact, View::Kernel] {
            assert!(
                matches!(
                    digest::ndjson_view(text.as_bytes(), view, false, &mut |_| Ok(())),
                    Err(digest::Error::Invalid { .. })
                ),
                "{value}"
            );
        }
    }
}

const PROOF: &str = r#"{"in":1,"str":{"pre":0,"str":"P"}}
{"ie":0,"sort":0}
{"byteArrayVal":"00ff00","ie":1}
{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":1}}"#;

#[test]
fn proof_only_marker_and_default_visitor_decline() {
    struct Legacy;
    impl Visit<'_> for Legacy {
        type Error = ();
        fn open_block(&mut self, _: &BlockRef) -> bool {
            false
        }
        fn expr(&mut self, _: u32, _: &Expr<'_>) -> Result<(), ()> {
            panic!("decline before MAIN, even for lazy visitors");
        }
    }
    let text = ndjson(PROOF);
    let b = pack(&text);
    let f = File::open(&b).unwrap();
    let proofs = f.section(SEC_PROOFS).unwrap();
    assert_eq!(f.body(proofs), &[20, 3, 0, 255, 0]);
    assert_eq!(
        index::lookup(&f, &index::key_of_dotted("P")).unwrap().block,
        Some((proofs.offset, 5))
    );
    assert_eq!(unpack(&b), text);
    assert_eq!(slice(&b, "P"), b);
    let Err(Stop::File(e)) = decode(&f, &mut Legacy) else {
        panic!("expected decline")
    };
    assert_eq!(
        (e.class, e.place, e.offset),
        (Class::MustUnderstand, Place::Directory, f.trailer + 20)
    );
    assert!(matches!(e.outcome(), Outcome::Declined(_)));
    let main = pack(&ndjson(r#"{"byteArrayVal":"","ie":0}"#));
    assert!(matches!(decode(&File::open(&main).unwrap(), &mut Legacy),
        Err(Stop::File(e)) if e.class == Class::MustUnderstand));
    let plain = pack(&ndjson(r#"{"in":1,"str":{"pre":0,"str":"P"}}"#));
    assert!(decode(&File::open(&plain).unwrap(), &mut Legacy).is_ok());

    // Turn the marker into an unknown informational section, or damage
    // just the proof's length. The error belongs to P in either case.
    for (at, change, class) in [
        (f.trailer + 20, &[77, 0, 0, 0][..], Class::Tag),
        (proofs.offset + 1, &[4], Class::Truncated),
        (proofs.offset + 1, &[0x83, 0], Class::VarintNonMinimal),
    ] {
        let mut broken = b.clone();
        broken[at as usize..][..change.len()].copy_from_slice(change);
        common::same_outcomes(&broken).unwrap();
        let Outcome::Rejected(e) = verify(&broken) else {
            panic!("expected {class:?}")
        };
        assert_eq!(
            (e.class, e.place, e.offset, e.record),
            (class, Place::Section(SEC_PROOFS), proofs.offset, 1)
        );
        assert_eq!(e.theorem.as_deref(), Some("P"));
        assert!(digest::of_susz(&broken).is_err());
    }
}

#[test]
fn shared_literal_is_one_main_expression_reached_from_the_block() {
    let b = pack(&ndjson(
        r#"{"in":1,"str":{"pre":0,"str":"A"}}
{"in":2,"str":{"pre":0,"str":"P"}}
{"byteArrayVal":"61","ie":0}
{"ie":1,"strVal":"a"}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
{"app":{"arg":0,"fn":0},"ie":2}
{"thm":{"all":[2],"levelParams":[],"name":2,"type":1,"value":2}}"#,
    ));
    let f = File::open(&b).unwrap();
    let mut m = f.main();
    let mut ids = vec![];
    for e in m.by_ref() {
        if let Event::Expr { id, expr } = e.unwrap() {
            ids.push((id, expr));
        }
    }
    assert!(matches!(
        ids.as_slice(),
        [(0, Expr::ByteArray(b"a")), (1, Expr::Str("a"))]
    ));
    let st = m.into_state();
    assert_eq!(st.frontier[2], [0]);
    let mut block = Block::new(&b, &st, st.blocks[0]);
    assert!(matches!(
        block.next(),
        Some(Ok((0, Expr::App(Ref::Main(0), Ref::Main(0)))))
    ));
    assert_eq!(pack(&unpack(&b)), b);
    assert_eq!(
        parts::named(&b, 2).unwrap().lits,
        [
            parts::LIT_BYTE_ARRAY_SIG,
            parts::LIT_STR_SIG | parts::LIT_BYTE_ARRAY_VAL
        ]
    );
}

#[test]
fn digest_and_parts_separate_strings_bytes_and_naturals() {
    use sha2::{Digest, Sha256};
    let expected = Sha256::digest([0x2e, 1, 0, 0, 0, 0, 0, 0, 0, b'a']);
    for mut enc in [Enc::new(), Enc::with_view(View::Kernel), Enc::for_parts()] {
        let h = enc.byte_array_lit(b"a");
        assert_eq!(h, expected[..16]);
        assert_ne!(h, enc.str_lit(b"a"));
        assert_ne!(h, enc.nat_le(b"a"));
    }
    let literal = r#""byteArrayVal":"61""#;
    let text = ndjson(&format!(
        r#"{{"in":1,"str":{{"pre":0,"str":"A"}}}}
{{{literal},"ie":0}}
{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}}}"#
    ));
    for text in [text, ndjson(&PROOF.replace("00ff00", "61"))] {
        let b = pack(&text);
        let s = pack(&text.replace(literal, r#""strVal":"a""#));
        assert!(File::open(&s).unwrap().section(SEC_BYTE_ARRAY).is_none());
        for v in [View::Exact, View::Kernel] {
            let hash = |x: &[u8]| {
                digest::susz_view(x, v, false, &mut |_| Ok(()))
                    .unwrap()
                    .digest
            };
            assert_ne!(hash(&b), hash(&s));
        }
        let p = parts::parts(&b, 1).unwrap();
        assert_eq!(p.consts, parts::parts(&b, 4).unwrap().consts);
        let ps = parts::parts(&s, 1).unwrap();
        let in_proof = text.contains("\"thm\"");
        assert_eq!(
            parts::equal(&p.consts[0], &ps.consts[0]),
            [in_proof, !in_proof, true]
        );
        let named = parts::named(&b, 2).unwrap();
        assert_eq!(
            named.lits,
            [if in_proof {
                parts::LIT_BYTE_ARRAY_VAL
            } else {
                parts::LIT_BYTE_ARRAY_SIG
            }]
        );
        let keys = statickey::keys(&p, &named);
        let names: Vec<_> = statickey::IMPLIED
            .iter()
            .enumerate()
            .filter(|(i, _)| keys.implied[0] >> i & 1 != 0)
            .map(|(_, n)| n.join("."))
            .collect();
        assert_eq!(
            names,
            [
                "Nat",
                "Nat.zero",
                "Nat.succ",
                "List",
                "List.nil",
                "List.cons",
                "ByteArray",
                "Array",
                "Array.mk",
                "UInt8",
                "UInt8.ofNat"
            ]
        );
        assert_eq!(
            keys.implied_sig[0],
            if in_proof { 0 } else { keys.implied[0] }
        );
    }
}

#[test]
fn implicit_dependencies_and_slicing() {
    // Separate axioms make each dependency observable independently.
    let mut records = String::new();
    for (id, (pre, name)) in [
        (0, "ByteArray"),
        (0, "UInt8"),
        (2, "ofNat"),
        (0, "Array"),
        (4, "mk"),
        (0, "List"),
        (6, "cons"),
        (6, "nil"),
        (0, "Nat"),
        (0, "Other"),
        (0, "P"),
    ]
    .iter()
    .enumerate()
    {
        records.push_str(&format!(
            "{{\"in\":{},\"str\":{{\"pre\":{pre},\"str\":\"{name}\"}}}}\n",
            id + 1
        ));
    }
    records.push_str("{\"ie\":0,\"sort\":0}\n");
    for id in 1..=10 {
        records.push_str(&format!(
            "{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":{id},\"type\":0}}}}\n"
        ));
    }
    records.push_str(
        r#"{"byteArrayVal":"ff","ie":1}
{"thm":{"all":[11],"levelParams":[],"name":11,"type":0,"value":1}}"#,
    );
    for (literal, marker) in [(r#""byteArrayVal":"ff""#, true), (r#""strVal":"a""#, false)] {
        let b = pack(&ndjson(&records.replace(r#""byteArrayVal":"ff""#, literal)));
        let a = axioms(
            &b,
            &AxiomsOptions {
                roots: vec!["P".into()],
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(a.unused, ["Other"]);
        let s = slice(&b, "P");
        let f = File::open(&s).unwrap();
        assert_eq!(f.counts[3], 10);
        assert_eq!(f.section(SEC_BYTE_ARRAY).is_some(), marker);
        assert_eq!(slice(&s, "P"), s);
        let other = slice(&b, "Other");
        assert!(File::open(&other)
            .unwrap()
            .section(SEC_BYTE_ARRAY)
            .is_none());
    }
}
