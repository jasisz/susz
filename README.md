<p align="center"><img src="assets/logo.svg" width="128" height="128" alt="Susz logo: a dried apple ring with five seeds"></p>

# Susz

Susz is a binary format for Lean 4 kernel exports. It holds the same thing as
a [lean4export](https://github.com/leanprover/lean4export) 3.1 ndjson file,
just without the JSON. Exports in format 3.2, whose inductive types carry the
five flags of the kernel renovation ([lean4#16595](https://github.com/leanprover/lean4/pull/16595)),
are packed too: their blocks keep the flags, kept apart from blocks without
them, and a file has them on every inductive block or on none (spec,
sections 5.2 and 9.2). So are exports of the renovated Lean, which no longer
has `isReflexive` (a kernel computes it): their blocks leave it out too
(kind 8, spec Appendix D).

Why bother:

- It's about ten times smaller than the ndjson, and two to three times
  smaller when both are compressed. Mathlib: 6.18 GB of ndjson against
  637 MB of Susz; with `gzip -6`, 975 MB against 367 MB; with `zstd -19`,
  656 MB against 334 MB.
- A checker doesn't have to parse text, so reading the environment is cheap.
- Proofs used by only one theorem sit in their own blocks. A checker can skip
  them until it needs them, or check them in parallel.
- An optional index lets you find a declaration and its proof by name, if you
  only want to check part of a file.

A checker that reads Susz trusts nothing in
it and checks every count, offset and reference itself, so you don't have to
trust the tool that wrote it either.

The format is described in [docs/spec.md](docs/spec.md).
[docs/OPEN.md](docs/OPEN.md) tells which questions came up while
implementing it, and why the spec answers them the way it does.

This repository is the reference implementation: a packer (ndjson to Susz), a
reader that checks the structure, and a command-line tool.

## Install

```sh
cargo install susz
cargo install susz --features mmap   # Susz inputs are mapped, not read
```

Or the latest from this repository: `cargo install --git https://github.com/jasisz/susz`.

The crate's version is not the format's. Every release so far, 0.8 included, writes and reads Susz 1 ([docs/spec.md](docs/spec.md)), so files packed by any of them read with any other, except that a reader declines a file with a must-understand section newer than itself (FLAGS before 0.4, NOREFL before 0.5, BYTEARRAY and NONDEP before 0.8). 0.2.0 changed only the library's `digest` API; 0.2.1 adds `digest --kernel` (spec 9.4); 0.2.2 converts big Nat literals with dashu-int instead of malachite (LGPL), with the same bytes, and packs `mdata` without `data` (spec 9.1). 0.3.0 adds `susz::pack::Packer`, which packs records handed over one at a time, without ndjson, into the same bytes. 0.4.0 packs and reads lean4export 3.2 exports with the inductive flags of the kernel renovation ([lean4#16595](https://github.com/leanprover/lean4/pull/16595)) under the 2026-11-24 revision of the spec (flagged blocks of kind 7 and the must-understand FLAGS section); the API gains `format::IndFlags`, `pack::IndType::flags`, `read::IndType::flags`, `read::Inductive::flagged`, `digest::IndType::flags` and `read::Class::FlagsSection`. Files from 3.1 exports come out byte for byte as before. 0.5.0 packs and reads exports without `isReflexive` (Lean after lean4#16595) under the second 2026-11-24 revision (Appendix D: kind 8 and the must-understand NOREFL section); `is_reflexive` becomes `Option<bool>` in `pack::IndType`, `read::IndType` and `digest::IndType`, and the API gains `format::SEC_NOREFL` and `read::Inductive::reflexive`. Files from exports that carry `isReflexive` come out byte for byte as before. 0.5.1 packs mathlib about 25% faster on all cores (the names are computed beside the walk back), with the same bytes. 0.6.0 adds Kompot ([docs/kompot.md](docs/kompot.md), below): `susz kompot show`, `carry` and `parts`, and the modules `kompot`, `carry`, `allow`, `parts` and `statickey`; the Susz format and the bytes `pack` writes are unchanged. 0.7.0 changes the API: `pack` and `slice` always write INDEX; `--no-index`, `pack::Options::index` and `slice::SliceOptions::index` are gone, files without INDEX still read as before, and the bytes are those 0.6 writes with the index. INDEX's name table now walks the names' tree instead of sorting whole keys, so the index costs about nothing in wall time, and packing gives back its read buffers early (mathlib's peak 1.78 GB → 1.59 GB). 0.8.0 packs and reads Lean 4.38's byte array literals (Appendix E: tag 20 and the must-understand BYTEARRAY section) and keeps `letE.nondep` (Appendix F: tag 21 and the must-understand NONDEP section). A reader opts in to each with `supports_byte_arrays` and `supports_nondep`. The API gains `Expr::ByteArray`, `Packer::byte_array_lit` and `Packer::let_e_with_nondep`, and `Expr::Let` carries the flag. Kompot parts now keep binder names inside inductive blocks. Files without byte arrays and without `nondep` lets come out byte for byte as before. 0.8.1 refuses a declaration of the anonymous name with exit 2 instead of 1: Lean accepts it, Susz 1 cannot hold it.

## Usage

```sh
susz pack IN.ndjson OUT.susz [--threads N]
susz verify FILE.susz [--index]
susz unpack FILE.susz OUT.ndjson|-
susz slice IN.susz OUT.susz [--root NAME]... [--roots-file FILE] [--prefix NS]... [--threads N] [--quiet]
susz axioms FILE.susz [--root NAME]... [--roots-file FILE] [--prefix NS]... [--all] [--threads N] [--quiet]
susz digest FILE [--each] [--kernel]
susz digest A B [--kernel]
susz kompot show FILE.kompot [FILE.susz] [--top N] [--sha256]
susz kompot carry S.susz K.kompot S2.susz K2.kompot [--threads N] [--static-only]
susz kompot parts FILE.susz [--threads N]
```

`pack` converts an export. It uses all cores unless `--threads N` says how
many threads to use; the same export always gives the same bytes, no matter
how many threads. It always writes the index (INDEX); readers still take
files without one. The output only appears once it is complete, so you never end up with half a file.

`pack` reads the export once, in pieces, and never holds all of it. What it
does hold is the expressions: a 1-byte kind, two 4-byte columns for the
children and a 4-byte owner for each one, which is most of its memory. The
kind has a byte of its own so that the children's ids can use all 32 bits.
That costs about 100 MB on mathlib, and `pack` takes up to 2^32 − 1
expressions, as many as the format allows. Packing mathlib (105 million
expressions) on the M2 Pro below, median of three warm runs (with the
index, two):

| | wall | instructions | peak footprint | max RSS |
| --- | --- | --- | --- | --- |
| 1 thread | 5.1 s | 34.0 G | 1652 MB | 2053 MB |
| 4 threads | 2.2 s | 34.4 G | 1651 MB | 2149 MB |
| 8 threads | 1.8 s | 34.5 G | 1772 MB | 2298 MB |

(MB here are MiB.) The max RSS is higher than the footprint because the
columns `pack` is done with are handed back to the system as it goes; macOS
still counts those pages as resident until it needs them.

`verify` checks the structure of a file: framing, every record, every proof
block. It does not type-check anything; that's the checker's job. The first
problem is reported with where it is, for example
`PROOFS @ 18,342,117: block of Foo.bar, record 12: ...`. With `--index` it
also checks the index.

There are two kinds of problems `verify` can find. A malformed file
(`rejected: malformed: ...`) is one no packer should ever write. A
declaration failure (`rejected: declaration failure: ...`) comes from the
export itself: a theorem whose proof names a constant declared after it.
`pack` writes such an export as it is, and `verify` reports that theorem.

`unpack` turns a Susz file back into ndjson. Packing that again gives the same
bytes. Packing drops `mdata` and keeps `letE.nondep`. With `-` as the output, `unpack` writes the ndjson to
stdout as it goes, so it can feed a checker through a pipe without the
ndjson ever touching the disk (CFSG's is 169 GB):
`susz unpack cfsg.susz - | checker`. A file output only appears once it is
complete; on stdout, an error stops the stream and what was already written
stays written, so check the exit code.

`slice` writes a Susz file that holds only some declarations and everything
they depend on, in their original order: to check one heavy declaration of a
huge file on a small machine, say. The roots are named with `--root`
(repeatable), one per line in `--roots-file`, or by `--prefix NS`, which
takes every declaration whose dotted name starts with the string `NS`
(`--prefix ""` takes them all). Names are written as `verify` prints them. A
declaration depends on the constants and projections in its type, its value
or its proof block, on its mutual block (`all`), and an inductive block comes
whole, with its constructors and recursors. The kernel also introduces
dependencies (spec A.9). A Nat literal brings `Nat`. A byte array brings
`ByteArray`, `Array.mk`, `UInt8.ofNat`, the list constructors and their
types. A string brings `String`, `Char`, `List` and their constructors,
plus the byte array dependencies for Lean 4.38's UTF-8 projection.
Any quotient declaration brings all four. The output is the canonical file
of the export that keeps only those records, so `slice --prefix ""` of a
canonical file gives back its bytes. Slicing a slice by the same roots
changes nothing.
The roots keep their proofs and values, and so does every other declaration
kept.

`slice` maps or reads the input (`--features mmap` maps it) and reads MAIN
three times; PROOFS only for the proof blocks it keeps. It never holds the
whole file's terms. What it does hold for the whole input, besides what any
reader keeps (canonical names, about 40 bytes a name; frontier tables, 4
bytes an entry; 48 bytes a proof block): 9 bytes a MAIN expression (its
children, or the name of a constant), 8 bytes a reference from a
declaration to an expression or a name, and a bit for each name, level, MAIN
expression and declaration. The output is then built like `pack` builds it,
so that part grows with the slice. On FLT (4.1 GB, 209 M MAIN expressions,
12 M names, 1.7 M declarations), on the M2 Pro: `fermatLastTheoremThree`
(66 k declarations, 8.9 M expressions kept) takes 11.7 s and a 3.5 GB peak
footprint; `--prefix FreyPackage` (1.0 M declarations, 656 M expressions
kept, a 3.6 GB output) takes 86 s and 12.1 GB.

`axioms` lists the axioms some declarations depend on, like Lean's
`#print axioms`, without type-checking anything: the axiom declarations in
the closure `slice` would keep for the same roots (`--root`, `--roots-file`,
`--prefix`, and the same dependencies, proof blocks and kernel ones
included), one dotted name per line, sorted, on stdout. With no root and no
prefix it lists every axiom the file declares. `--all` lists every axiom the
file declares, each after `used ` or `unused `. It writes no file, and reads
what `slice` reads up to the closure. `--threads` is accepted as `slice`
takes it and changes nothing. On CFSG (35 GB, 728 M MAIN expressions, 42 M
declarations; mapped, on the M2 Pro: 150 s, 12.2 GB peak footprint, of
which reading MAIN is 81 s and the closure, 40 M declarations and 1.25 G
proof-block expressions, 68 s):

```sh
$ susz axioms cfsg.susz --root CFSGComparator.classification --all
used Classical.choice
used Quot.sound
used propext
unused sorryAx
```

The answer is about the dependency graph only: it says what the root rests
on if every declaration on the way checks.

`digest` tells whether two files hold the same declarations, whatever their
form: say, that a Susz file holds exactly what the ndjson export it was
packed from holds. FILE is a Susz file or an ndjson export (told apart by
the Susz magic, not by the name), and `-` reads either from stdin, so a
compressed export never has to touch the disk:

```sh
$ susz digest init.susz
147711de3f99a612f5601445ac6d248c8e0c1c30aa8c081d24741aad32239948
58170 declarations: 7 axiom, 15227 def, 42070 thm, 247 opaque, 4 quot, 615 inductive
$ zstd -d < init.ndjson.zst | susz digest -
147711de3f99a612f5601445ac6d248c8e0c1c30aa8c081d24741aad32239948
58170 declarations: 7 axiom, 15227 def, 42070 thm, 247 opaque, 4 quot, 615 inductive
```

The first line is the file digest, the second the declarations by kind; the
two lines are the same for both forms of one export. On stderr it says what
it read (names, levels, expressions: those counts differ between the forms,
since Susz drops `mdata`). The digest is SHA-256, over every declaration in
order, with names, levels and expressions hashed by structure. Ids, the
order of the records, the Susz layout and `mdata`
don't count; everything else in a declaration does, and so does the order
of the declarations. It is specified byte for byte in [spec section
9.3](docs/spec.md#93-digest), so anyone can compute it with their own code.

With `--each` it first prints one line per declaration, in file order:
its digest, its kind (`axiom`, `def`, `thm`, `opaque`, `quot`,
`inductive`) and its name (an inductive block's is its first type's;
control characters in a name are written `\xHH`). Two such listings can be
compared with `diff`. With two files `digest` compares them: `same: DIGEST`,
or how many declarations differ, the first ten of them by name (`changed`,
`only in A`, `only in B`, with their positions from #1), and whether the
two hold the same declarations in another order.

With `--kernel` it computes the kernel digest instead ([spec
9.4](docs/spec.md#94-kernel-digest)) to compare exporters. Binder names (of `forallE`, `lam`, `letE`) and
binder info do not count, and an inductive block's recursors count as a
set, not in the order they are listed. Everything else counts as in the
exact digest, including declaration names, level parameter names and the
order of types, constructors and rules. The output says which digest it
is: the digest line ends with ` (kernel)`, a comparison prints
`same (kernel): DIGEST` or `different (kernel): ...`. Its own tags keep
it apart from the exact digest: for a file with any declaration in it,
the two never coincide, so they cannot be mixed up.

Two exports of the RH/GRH project made from one Lean build by
`lean4export` and by `olean-export` differ in 687,868 of their 1,468,418
declarations by the exact digest: binder names, binder info, and the order
of `Lean.Syntax`'s auxiliary recursors. The kernel digest is built to make
such exports compare the same.

The ndjson is read by a parser of its own, which shares no code with
`pack`'s, so a bug in one would not hide on both sides. It reads what
`pack` reads (spec 9.2) and is as strict: a record kind or a key it does
not know is an error, not skipped. It holds 16 bytes for each name, level
and expression (and, with `--each` or two files, each name's component):
about 17 GB for the 1.07 billion expressions of the Riemann hypothesis
export. A Susz file is read with the reader, which checks everything
`verify` checks except rule P; a theorem that breaks rule P still has its
declaration. On the M2 Pro, one thread:

| | ndjson | Susz |
| --- | --- | --- |
| Init (331 MB ndjson, 34 MB Susz, 6.1 M expressions) | 1.0 s, 107 MB | 0.37 s, 99 MB |
| cedar (832 MB, 89 MB, 14.2 M expressions) | 2.5 s, 248 MB | 0.95 s, 246 MB |

(peak footprint). `--kernel` takes the same time and memory (Init: 0.97 s
and 0.35 s). The ndjson goes at about 320 MB/s, so the 61.6 GB of the
Riemann hypothesis export should take some 3 to 4 minutes (not measured).

### Kompot: checking again after a small change

A Kompot file (`.kompot`, [docs/kompot.md](docs/kompot.md)) is what one
kernel build learned while it checked one Susz file: each declaration's
outcome and which parts of other constants its check read. `susz kompot
carry` uses it to tell which declarations of a new export need no new
check, so the kernel checks only what changed and a random sample of the
rest. Gruszka and Pestka write and read such files (`--brew`, `--drink`):

```sh
gruszka --brew old.kompot old.susz                         # a full check that also writes old.kompot
susz kompot carry old.susz old.kompot new.susz new.kompot  # which declarations carry over
gruszka --drink new.kompot new.susz                        # checks the rest, and a sample of what carried
```

`kompot carry` reads both Susz files with every structural check and
writes K2, bound to S2. A declaration carries when its own content and
every part it read are unchanged (by its trace), or else when its static
key, a hash of its content and of everything it depends on, is unchanged
(section 7). It prints how many declarations carried and, for the others,
why not. Both Susz files are pinned (identity, times and SHA-256) before
they are read and checked again before K2 is written; if either changed,
nothing is written. It uses all cores unless `--threads N` is given.
`--static-only` carries by the static key alone, for testing. A Kompot file is only valid with the kernel build that wrote it
and the Susz file it is bound to: the kernel refuses a file another build
or other settings wrote.

`kompot show` prints what a Kompot file holds: its binding, the build
that wrote it, the outcomes by kind and the declarations that read the
most (`--top N`, with their names when the Susz file is given). Given the
Susz file, it checks only that the counts match; `--sha256` also hashes
the file and checks it against the binding, the only check that the
Kompot file belongs to it. `kompot parts` hashes each constant's name and
parts and prints one SHA-256 over them, for testing.

## Exit codes

| command | 0 | 1 | 2 |
| --- | --- | --- | --- |
| `pack` | written | the input is not a valid export (bad JSON, an id that is missing or used twice, a cut-off line, a name declared twice) | couldn't pack it (a limit, a declaration of the anonymous name, something this version doesn't know, I/O, a bug) |
| `verify` | fine | malformed, or a declaration fails | needs a newer reader, past a limit, or unreadable |
| `unpack` | written | broken | needs a newer reader, or I/O |
| `slice` | written | the input is rejected, a root names no declaration, or no declaration matches | needs a newer reader, I/O, a limit, or a bug |
| `axioms` | listed | the input is rejected, a root names no declaration, or no declaration matches | needs a newer reader, or unreadable |
| `digest` | printed, or the two are the same | the two differ | a file is malformed, not a valid export, needs a newer reader, unreadable, or I/O |
| `kompot show` | shown | the Kompot file is malformed, or the Susz file given is malformed or does not match it (counts; with `--sha256`, the hash) | a file needs a newer reader, unreadable, or I/O |
| `kompot carry` | written | K is malformed or not bound to S, or S or S2 is malformed or cannot be read by this version | K needs a newer reader, a Susz file changed during the carry, unreadable, or I/O |
| `kompot parts` | printed | the Susz file is malformed or cannot be read by this version | unreadable |

A panic counts as a bug: exit 2, and the partial output is removed.

## Library

```rust
let bytes = std::fs::read("Init.susz")?;
match susz::verify(&bytes) {
    susz::Outcome::Accepted(summary) => println!("{:?}", summary.counts),
    susz::Outcome::Rejected(e) | susz::Outcome::Declined(e) => println!("{e}"),
}
```

To read a file into your own structures, use `susz::read::decode`. It goes
over the file once. Each record is checked as it is read and then handed to
your implementation of `susz::read::Visit`: names, levels and expressions in
file order, and each declaration right after its proof block. Strings, byte
arrays and name components are borrowed from the file. Names, levels and
expressions come without an allocation of their own. An inductive declaration
builds a few vectors. There is no need to call `verify` first.

Lean 4.38 byte array literals arrive as `Expr::ByteArray(&[u8])`. A visitor
must opt in with `supports_byte_arrays` after implementing them in MAIN
and in proofs, including delayed proofs. By default `decode` declines a
file with the BYTEARRAY section before handing over any records, even
when the only literal is inside a proof. A binary built with Susz 0.7.1
declines such a file when opening it. See [spec Appendix E](docs/spec.md#appendix-e-byte-array-literals-2026-12-21).

`Expr::Let(name, ty, value, body, nondep)` preserves the exported flag.
Opt in with `supports_nondep` to read files announcing NONDEP, including
proof-only uses. `Packer::let_e` writes false and `let_e_with_nondep`
takes the bit explicitly. Both digests keep it. The kernel digest ignores
binder names and info even when they affect nested inductive types.
Use Kompot for verdict reuse. See [Appendix F](docs/spec.md#appendix-f-nondependent-lets-2026-12-22).

For supported files and a visitor that opens every block and runs to
completion, `decode` and `verify` agree on acceptance and error location.

That last part takes a little care. The spec reports an error in MAIN before
an error inside a proof block, but a single pass meets a block before the
rest of MAIN. So when a block turns out broken, `decode` stops calling your
visitor, checks the rest of MAIN anyway, and reports the block's error only
if MAIN has none.

```rust
use susz::read::{decode, Expr, File, Visit};

struct Count(u64);

impl<'a> Visit<'a> for Count {
    type Error = ();
    fn supports_byte_arrays(&self) -> bool { true }
    fn expr(&mut self, _id: u32, _e: &Expr<'a>) -> Result<(), ()> {
        self.0 += 1;
        Ok(())
    }
    fn block_expr(&mut self, _k: u32, _e: &Expr<'_>) -> Result<(), ()> {
        self.0 += 1;
        Ok(())
    }
}

let file = File::open(&bytes)?;
let mut count = Count(0);
match decode(&file, &mut count) {
    Ok(_) => println!("{} expressions", count.0),
    Err(e) => println!("{e:?}"),
}
```

A proof block can also wait. Return `false` from `Visit::open_block` and
decode the block when you need it with `susz::read::decode_block`, which
checks it the same way. `Decoded::unread` counts the blocks left like that.
The file only counts as accepted once each of them has been decoded without
an error.

What reading costs, on the same M2 Pro as below, files mapped, median of
three warm runs. The `decode` rows use a visitor that adds up every field it
is given, so they do a little more than `verify`. "Before" is the reader
before `decode` existed, where a checker that wanted the records had to read
the file a second time.

| | Init: instructions, wall | mathlib: instructions, wall, peak footprint |
| --- | --- | --- |
| `verify`, before | 1.75 G, 0.14 s | 29.8 G, 2.7 s, 210 MiB |
| `verify`, 0.1.0 | 0.82 G, 0.11 s | 13.4 G, 1.9 s, 182 MiB |
| `verify` | 0.51 G, 0.07 s | 8.1 G, 1.3 s, 183 MiB |
| `verify`, then the records again, before | 3.64 G, 0.29 s | 62.6 G, 5.7 s, 335 MiB |
| `decode`, each block at its theorem, 0.1.0 | 1.14 G, 0.12 s | 19.0 G, 2.2 s, 198 MiB |
| `decode`, each block at its theorem | 0.82 G, 0.09 s | 13.6 G, 1.8 s, 198 MiB |
| `decode`, then each block with `decode_block` | 0.81 G, 0.08 s | 13.4 G, 1.6 s, 210 MiB |

Most of the gain over the old reader is not the single pass itself. Varints
of two to eight bytes are read with one 8-byte load instead of a byte at a
time, and the common records (applications, binders, constants, names,
frontier entries) take a fast path: read from a fixed window of the file with
plain loads, accepted only when every check passes, and otherwise read again
by the checked reader, which gives the error and its place. Of the 13.6 G of
`decode` on mathlib, about 5 G is the visitor adding up the fields.

The pieces underneath are public too: `susz::read::File::open` opens a file
and checks its framing, `File::main()` walks the records, `susz::read::Block`
reads one proof block, `susz::pack::pack_file` packs,
`susz::unpack::unpack` writes ndjson to any `Write`, and
`susz::slice::slice_file` slices and `susz::axioms::axioms` lists the
axioms of a closure.

`susz::index::Lookup` finds declarations by name. It decodes the index once
and keeps its place in MAIN between lookups. The binary search is the cheap
part. Each lookup also has to decode MAIN up to the declaration it finds,
unless an earlier lookup already went that far. For a declaration near the
end of mathlib that is nearly all of MAIN. `susz::index::lookup` does one
lookup from scratch.

### Packing from records

A program that already holds the records, such as an exporter reading
`.olean` files, does not have to write ndjson for `pack` to read again. It
hands the records to a `susz::pack::Packer` one at a time: the header first
(`meta`), then names, levels, expressions and declarations, each through the
method named after its ndjson record, with lean4export's ids. The packer
checks what `pack` checks, and the file is byte for byte the one `pack`
writes from the same records as ndjson.

```rust
use susz::pack::{Binder, Decl, Head, Options, Packer};

// theorem id_p : ∀ (p : Prop), p → p := fun p h => h
let mut p = Packer::new();
p.meta(r#"{"exporter":{"name":"me","version":"0"},"format":{"version":"3.1.0"}}"#)?;
p.name_str(1, 0, "id_p")?;
p.name_str(2, 0, "p")?;
p.name_str(3, 0, "h")?;
p.sort(0, 0)?; // Prop
p.bvar(1, 0)?;
p.bvar(2, 1)?;
p.pi(3, Binder::Default, 3, 1, 2)?; // (h : p) → p
p.pi(4, Binder::Default, 2, 0, 3)?; // ∀ (p : Prop), p → p
p.lam(5, Binder::Default, 3, 1, 1)?; // fun (h : p) => h
p.lam(6, Binder::Default, 2, 0, 5)?; // fun (p : Prop) (h : p) => h
p.decl(&Decl::Thm {
    head: Head { name: 1, level_params: vec![], ty: 4 },
    value: 6,
    all: vec![1],
})?;
let stats = p.write_file("id_p.susz", &Options::default())?;
```

The whole program is [examples/pack_records.rs](examples/pack_records.rs):
`cargo run --example pack-records -- id_p.susz`. Nat literals go in as
decimal (`nat_decimal`) or as little-endian bytes (`nat_le`), whichever the
producer holds. Pass byte array literals to `byte_array_lit` as raw bytes.
In ndjson, `byteArrayVal` takes a string of lowercase hex pairs, including
`""` for the empty array. [susz-olean](https://github.com/jasisz/susz-olean) packs
`.olean` files this way.

### Kompot

`susz::kompot` reads and writes Kompot files (`Kompot::read`,
`Kompot::to_bytes`) and pins files for a run (`kompot::Pin`,
`kompot::pin_executable`). `susz::carry::carry` carries a Kompot file to a
new export, as `susz kompot carry` does. `susz::allow::Allow` derives the
allow-lists of a sample, the parts each sampled declaration may read; both
kernels use it. `susz::parts` and `susz::statickey` compute the parts and
the static keys `carry` compares. The format and the rules a kernel
follows are in [docs/kompot.md](docs/kompot.md); section 9 is for kernel
authors.

### Memory-mapped files

The reader only wants a `&[u8]`, so a memory-mapped file works as well as one
read into memory. With the cargo feature `mmap`, `susz::open_mmap(path)` maps
a file read-only and gives back something that derefs to `[u8]`. If the file
can't be mapped (a pipe, say), it reads it into memory instead.

The feature is off by default and is the only thing that pulls in a
dependency (`memmap2`). Cargo has no dependencies just for a binary, so
turning it on by default would give every library user `memmap2` too. That's
why the `susz` command uses mmap only when built with `--features mmap`, and
reads the file otherwise.

`open_mmap` is `unsafe`, for a plain reason: nothing may truncate or change
the file while it is mapped. A change shows up in bytes the reader already
checked, and a truncation makes the next read of a lost page raise `SIGBUS`.
The `susz` command treats its input as a file it doesn't own. It maps it
read-only and never writes to it, and on Linux and macOS it catches `SIGBUS`:
it says the file was truncated or couldn't be read, removes any partial
output, and exits 2.

What it buys, measured on mathlib (Susz 623 MB with INDEX, 608 MB without) on
an M2 Pro, median of three warm runs, with the reader as it was before
`decode` (it is faster now, see above, but mapping changes the same things):

| | wall | instructions | peak footprint | max RSS |
| --- | --- | --- | --- | --- |
| `verify`, read | 2.9 s | 31.3 G | 817 MB | 818 MB |
| `verify`, mmap | 3.0 s | 31.2 G | 210 MB | 818 MB |
| `verify --index`, read | 4.9 s | 48.5 G | 994 MB | 994 MB |
| `verify --index`, mmap | 4.9 s | 48.2 G | 373 MB | 995 MB |
| one late `Lookup`, read | 1.6 s | 16.2 G | 895 MB | 895 MB |
| one late `Lookup`, mmap | 1.6 s | 15.9 G | 273 MB | 594 MB |

(MB here are MiB.) The peak footprint is the memory that belongs to the
process alone. Mapped pages are part of the system's file cache: they count
in the resident size, but the system can drop them and read them again. So
mmap gives the file's size back as private memory, and saving the copy
saves 0.3 to 1.7% of the instructions. The wall time stays the same. A lookup never touches
PROOFS, so those pages are never even read in.

Cold is less rosy. On a fresh copy of the file, written with the cache turned
off for it, mmap was slower: 3.7 s against 2.9 s for `verify`, 1.9 s against
1.6 s for the lookup, in two runs each on a busy machine. Telling the system
the reads would be sequential didn't help.

The reader has one limit of its own: a string component of a name must be
shorter than 2^32 − 2 bytes. A longer one makes it decline.

## Tests

```sh
cargo test --release                 # unit tests, vectors, init-prelude
cargo test --release -- --ignored    # Init, about 20 s
cargo run --example gen-vectors      # regenerate tests/vectors/
```

CI runs the unit tests, the vectors and init-prelude, with and without the
`mmap` feature. It does not run Init or mathlib, and there is no fuzzing
yet.

`tests/vectors/` has small hand-made files: some that must be accepted, and
for each rule a copy of one of them broken in exactly that way, with the error
it should give. The declarations in them are real ones a kernel accepts
(checked with [Pestka](https://github.com/jasisz/pestka)), so you can run a
full checker on them, not just a reader.

`tests/renovation/` holds two format 3.2 exports from
lean-kernel-arena's renovation tests (SBool, LAnd); `tests/renovation.rs`
checks that the flags are packed, read, unpacked and digested, and that a
3.2 export without them, or an export mixing types with and without them,
is refused. It also holds ImpMutB from lean-kernel-arena-beta, exported by
Lean `pr-release-16595-55bd690` without `isReflexive`; `tests/reflexive.rs`
checks kind 8 the same way.

`tests/corpus/init-prelude.ndjson.gz` is a lean4export export of Lean's
`Init.Prelude` (see [tests/corpus/README.md](tests/corpus/README.md)). The
corpus tests pack it, check the result, unpack it and pack it again. If the
file is missing they skip it, unless `SUSZ_REQUIRE_CORPORA=1` is set, as in
CI. Larger exports such as Init are read from `SUSZ_CORPORA` (default
`~/pestka-corpora`) and skipped if they aren't there.

## License

MIT or Apache 2.0, at your option. See [LICENSE-MIT](LICENSE-MIT) and
[LICENSE-APACHE](LICENSE-APACHE).
