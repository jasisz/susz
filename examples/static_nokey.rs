//! static_nokey S.susz: why declarations have no static key (Kompot 7.2):
//! the root causes (a name not declared before, an implied name declared
//! at or after) and how many inherit it from a dependency.

use std::collections::HashMap;
use susz::parts::{self, UNDECLARED};
use susz::read::{Decl, Event, File};
use susz::statickey::{self, IMPLIED};

fn main() {
    let path = std::env::args().nth(1).unwrap();
    let bytes = std::fs::read(&path).unwrap();
    let p = parts::parts(&bytes, 4).unwrap();
    let n = parts::named(&bytes, 4).unwrap();
    let k = statickey::keys(&p, &n);
    let mut heads = Vec::new();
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
    let mut why: HashMap<String, (u64, String)> = HashMap::new();
    let mut inherit = 0u64;
    let mut none = 0u64;
    for d in 0..p.decls() as u32 {
        if k.key[d as usize].is_some() {
            continue;
        }
        none += 1;
        let mut r: Option<String> = None;
        for &x in n.sig.get(d).iter().chain(n.val.get(d)) {
            if x == d {
                continue;
            }
            if x == UNDECLARED {
                r = Some("names a constant declared nowhere".into());
                break;
            }
            if x > d {
                r = Some(format!("names a later declaration ({})", dn(x)));
                break;
            }
        }
        if r.is_none() {
            let set = k.implied[d as usize];
            for (i, &e) in k.implied_decl.iter().enumerate() {
                if set >> i & 1 != 0 && e != UNDECLARED && e >= d {
                    r = Some(format!("implied {} declared at or after it", IMPLIED[i].join(".")));
                    break;
                }
            }
        }
        match r {
            Some(r) => {
                let e = why.entry(r).or_insert((0, dn(d)));
                e.0 += 1;
            }
            None => inherit += 1,
        }
    }
    println!("{path}: {} declarations, {none} without a key: {inherit} through a dependency", p.decls());
    let mut v: Vec<_> = why.into_iter().collect();
    v.sort_by_key(|a| std::cmp::Reverse(a.1 .0));
    for (r, (c, eg)) in v.iter().take(15) {
        println!("  {c}: {r} (e.g. {eg})");
    }
}
