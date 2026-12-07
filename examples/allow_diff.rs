//! The trap's allow-list derived from S' and K' ([`susz::carry::Allow`])
//! from its file (`FileSource`) against the closure an older `carry` wrote into K' (susz 8c828a8 and
//! before, Kompot draft 10 with closures materialized).
//!
//! `cargo run --release --example allow_diff -- S2.susz OLD.kompot NEW.kompot [THREADS]`
//!
//! OLD and NEW carried the same K from the same S to S2: OLD by the older
//! `carry`, NEW by this one. Their outcomes must be equal; for every
//! carried declaration the allow-list derived from NEW must equal OLD's
//! reads. Prints the counts, the first mismatches, and exits 1 on any.

use susz::carry::Allow;
use susz::kompot::{Kompot, Outcome};

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 4 {
        eprintln!("usage: allow_diff S2.susz OLD.kompot NEW.kompot [THREADS]");
        std::process::exit(2);
    }
    let threads: usize = a.get(4).and_then(|x| x.parse().ok()).unwrap_or(4);
    let s2 = std::fs::read(&a[1]).unwrap();
    let read = |p: &str| Kompot::read(&std::fs::read(p).unwrap()).unwrap();
    let (old, new) = (read(&a[2]), read(&a[3]));
    assert_eq!(old.binding, new.binding, "bindings differ");
    assert_eq!(old.outcomes, new.outcomes, "outcomes differ");
    let t = std::time::Instant::now();
    let src = susz::allow::FileSource::new(&s2).unwrap();
    let allow = Allow::new(&src, &new.producer);
    let built = t.elapsed();
    let ds: Vec<u32> = (0..new.outcomes.len() as u32)
        .filter(|&d| new.outcomes[d as usize] == Outcome::Carried)
        .collect();
    let t = std::time::Instant::now();
    let got = allow
        .reads_all(&ds, |d| &new.traces[d as usize], threads)
        .unwrap();
    let derived = t.elapsed();
    let (mut bad, mut untraced, mut reads, mut listed) = (0usize, 0usize, 0usize, 0usize);
    for (&d, g) in ds.iter().zip(&got) {
        let (o, n) = (&old.traces[d as usize], &new.traces[d as usize]);
        untraced += n.untraced as usize;
        reads += g.len();
        listed += n.reads.len();
        if o.untraced != n.untraced || o.absent != n.absent || *g != o.reads {
            bad += 1;
            if bad <= 5 {
                let extra: Vec<_> = g.iter().filter(|x| !o.reads.contains(x)).take(5).collect();
                let miss: Vec<_> = o.reads.iter().filter(|x| !g.contains(x)).take(5).collect();
                eprintln!(
                    "mismatch: declaration {d} (untraced {}): derived {} reads, old {}; extra {extra:?}, missing {miss:?}",
                    n.untraced,
                    g.len(),
                    o.reads.len()
                );
            }
        }
    }
    println!(
        "{}: {} carried ({untraced} by the static key): {reads} allow-list reads derived ({listed} listed in NEW); {bad} mismatches; MAIN read in {:.2} s, derived in {:.2} s ({} of {} declarations' sig or value walked)",
        a[1],
        ds.len(),
        built.as_secs_f64(),
        derived.as_secs_f64(),
        allow.walked(),
        allow.decls()
    );
    std::process::exit(if bad == 0 { 0 } else { 1 });
}
