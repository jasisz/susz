//! static_subset S.susz K.kompot [--all]: tests Kompot's static key (section
//! 7.2) against a kernel's traces of S. For every accepted definition,
//! theorem or opaque D with a trace:
//!
//! - every constant D's trace lists a read of (a value or hints opened, a
//!   built-in found) is in D's Merkle closure: reached from D by the names
//!   of the records a key hashes (an opaque's value left out when it is
//!   reached by its sig key) and by implied references; a value or hints
//!   read of a constant reached only by its sig key is a miss;
//! - every built-in D's trace lists as absent is an implied name of some
//!   declaration of that closure.
//!
//! A miss means the static key leaves out something the kernel looked at:
//! the trigger table, or the key's definition, is wrong. Prints the counts
//! and the first misses by name. Walks each closure only until every
//! target is found (a miss walks it all).

use std::collections::HashMap;
use susz::kompot::{dotted, name, Kompot, Outcome, Part, Trace};
use susz::parts::{self, UNDECLARED};
use susz::read::{Decl, Event, File};
use susz::statickey::{self, IMPLIED};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (s_path, k_path) = (&args[0], &args[1]);
    let threads = 4;
    let t0 = std::time::Instant::now();
    let bytes = std::fs::read(s_path).unwrap();
    let p = parts::parts(&bytes, threads).unwrap();
    let n = parts::named(&bytes, threads).unwrap();
    let keys = statickey::keys(&p, &n);
    let k = Kompot::read(&std::fs::read(k_path).unwrap()).unwrap();
    assert_eq!(k.outcomes.len(), p.decls(), "K is bound to S");
    // names of declarations, for the report
    let mut heads: Vec<u32> = Vec::new();
    let state = {
        let f = File::open(&bytes).unwrap();
        let mut m = f.main();
        for ev in m.by_ref() {
            if let Event::Decl { decl, .. } = ev.unwrap() {
                heads.push(match &decl {
                    Decl::Axiom { head, .. }
                    | Decl::Defn { head, .. }
                    | Decl::Thm { head, .. }
                    | Decl::Opaque { head, .. }
                    | Decl::Quot { head, .. }
                    | Decl::ThmBlock { head, .. } => head.name,
                    Decl::Inductive(i) => i.types[0].head.name,
                });
            }
        }
        m.into_state()
    };
    let dn = |d: u32| state.name_display(&bytes, heads[d as usize]);
    // PRODUCER's builtins as IMPLIED indexes (None: not an implied name)
    let implied_names: Vec<_> = IMPLIED.iter().map(|x| name(x)).collect();
    let bi: Vec<Option<usize>> = k
        .producer
        .builtins
        .iter()
        .map(|b| implied_names.iter().position(|x| x == b))
        .collect();
    let nd = p.decls();
    let mut mode = vec![0u8; nd]; // 0 unseen, 1 sig, 2 full
    let mut stack: Vec<u32> = Vec::new();
    let mut touched: Vec<u32> = Vec::new();
    let (mut checked, mut reads, mut found_sig, mut absents) = (0u64, 0u64, 0u64, 0u64);
    let mut misses: HashMap<String, (u64, String)> = HashMap::new();
    let mut by_implied = 0u64;
    for d in 0..nd as u32 {
        let o = k.outcomes[d as usize];
        let t = &k.traces[d as usize];
        if !(o == Outcome::Accepted || o == Outcome::Carried)
            || t.untraced
            || !statickey::keyed_kind(n.kinds[d as usize])
        {
            continue;
        }
        checked += 1;
        // targets: (decl, needs full) and absent implied indexes
        let mut want: Vec<(u32, bool, u64)> = Vec::new();
        for &x in &t.reads {
            let (c, part) = Trace::split(x);
            let e = p.decl_of(c as u32);
            if e == d {
                continue;
            }
            reads += 1;
            let full = part != Some(Part::Sig);
            if !full {
                found_sig += 1;
            }
            want.push((e, full, x));
        }
        let mut want_abs: Vec<usize> = Vec::new();
        for &a in &t.absent {
            absents += 1;
            match bi[a as usize] {
                Some(i) => want_abs.push(i),
                None => {
                    let nm = dotted(&k.producer.builtins[a as usize]);
                    let m = misses
                        .entry(format!("absent {nm}: not an implied name"))
                        .or_insert((0, dn(d)));
                    m.0 += 1;
                }
            }
        }
        // the walk, until every target is met
        for &e in &touched {
            mode[e as usize] = 0;
        }
        touched.clear();
        stack.clear();
        mode[d as usize] = 2;
        touched.push(d);
        stack.push(d);
        let left = |want: &Vec<(u32, bool, u64)>, want_abs: &Vec<usize>, mode: &[u8]| {
            want.iter()
                .any(|&(e, full, _)| mode[e as usize] < if full { 2 } else { 1 })
                || !want_abs.is_empty()
        };
        let mut via_implied: Vec<u32> = Vec::new();
        while let Some(u) = stack.pop() {
            if !left(&want, &want_abs, &mode) {
                break;
            }
            let full = mode[u as usize] == 2;
            let set = if full {
                keys.implied[u as usize]
            } else {
                keys.implied_sig[u as usize]
            };
            want_abs.retain(|&i| set >> i & 1 == 0);
            let mut push = |x: u32, mode: &mut Vec<u8>, stack: &mut Vec<u32>| {
                if x == UNDECLARED || x > d {
                    return;
                }
                let m = if statickey::sig_only(n.kinds[x as usize]) { 1 } else { 2 };
                if mode[x as usize] < m {
                    if mode[x as usize] == 0 {
                        touched.push(x);
                    }
                    mode[x as usize] = m;
                    stack.push(x);
                }
            };
            for &x in n.sig.get(u) {
                push(x, &mut mode, &mut stack);
            }
            if full {
                for &x in n.val.get(u) {
                    push(x, &mut mode, &mut stack);
                }
            }
            for (i, &e) in keys.implied_decl.iter().enumerate() {
                if set >> i & 1 != 0 && e != UNDECLARED && e < d {
                    if mode[e as usize] == 0 {
                        via_implied.push(e);
                    }
                    push(e, &mut mode, &mut stack);
                }
            }
        }
        for &(e, full, x) in &want {
            if mode[e as usize] < if full { 2 } else { 1 } {
                let what = match Trace::split(x).1 {
                    Some(Part::Sig) => "sig (built-in found)",
                    Some(Part::Value) => "value",
                    _ => "hints",
                };
                let m = misses
                    .entry(format!("{what} of {} not in the closure", dn(e)))
                    .or_insert((0, dn(d)));
                m.0 += 1;
            } else if via_implied.contains(&e) {
                by_implied += 1;
            }
        }
        for &i in &want_abs {
            let m = misses
                .entry(format!("absent {}: no declaration of the closure implies it", IMPLIED[i].join(".")))
                .or_insert((0, dn(d)));
            m.0 += 1;
        }
    }
    let total: u64 = misses.values().map(|m| m.0).sum();
    println!(
        "{s_path}: {checked} accepted definitions, theorems and opaques with a trace; {reads} reads of other constants ({found_sig} sig reads: built-ins found; {by_implied} met by an implied reference), {absents} absent built-ins; misses {total} ({:.2} s)",
        t0.elapsed().as_secs_f64()
    );
    let mut v: Vec<_> = misses.into_iter().collect();
    v.sort_by_key(|a| std::cmp::Reverse(a.1 .0));
    for (what, (c, eg)) in v.iter().take(20) {
        println!("  MISS {c}: {what} (e.g. in {eg})");
    }
}
