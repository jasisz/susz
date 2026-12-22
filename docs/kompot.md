# Kompot (version 1)

Status: version 1, 2026-12-06, of a file whose header has major 0.
Implemented in susz 0.6.0 (`susz::kompot`, `susz kompot carry`), Gruszka and
Pestka (`--brew`, `--drink`). How it got here: Draft 8 kept
only what carrying needs: COSTS, scheduling by cost and strategy hints
were measured and dropped (section 10). Draft 9: a kernel no longer
records `sig` reads; `carry` derives them as a closure over the terms a
check can hold (section 6.1); since 2026-12-07 the reader of a sample
derives them for the trap, and K' holds only the listed reads.
Draft 10: carrying has two layers. A declaration carries by its trace, as
in draft 9, or else by its **static key** (section 7.2), a Merkle hash of
everything its records reach, values included. The static key is the
floor: Kompot carries at least what the key alone carries on every pair,
and carries for a producer that writes no traces at all. The traces are
on top: after an edit to a proof they carry orders of magnitude more
(section 10). Draft 10 after review: files are pinned for a run (rule 1),
a declaration carried by its key is trapped over its Merkle closure when
sampled, as one carried by its trace over its closure, both derived by the
reader of the sample (sections 7.1, 7.3), the static layer is used only for a
producer whose built-ins the key knows, and held `Nat.zero`, `Nat.succ`
and `String.ofList` are triggers (section 7.2).

A Kompot file (`.kompot`) is a kernel build's local memory of one Susz
file: for each declaration the outcome, and which parts of other
constants its check read. It is made from a Susz file, as kompot is made
from susz, and it is never used without it.

It has one use: **carrying verdicts to a new export.** A declaration whose
own content and every part it read are unchanged, or whose static key is
unchanged, need not be checked again by the same kernel build. Worth it when a project is checked again
after a small change: at the scale of CFSG a full check takes an hour.
A kernel writes the file with `--brew K` and uses one with `--drink K`
(section 9).

How much there is to carry (2026-12-03, CFSG 5437cdc against 965a077:
Lean v4.35.0-rc3 to v4.35.0, ten days of Mathlib, 300 CFSG files changed;
kernel digests, Susz 9.4, of all 39.66 million declarations): 99.16 % have
the same content, 0.81 % changed (most of them CFSG proofs touched by
linter fixes; 1,891 in `CertificateChecks`), 0.05 % were added or removed.
Same content is an upper bound: a declaration also carries only if what it
read is unchanged. Section 10 has what carried on slices.

## 1. Rules

1. **Binding.** A Kompot file belongs to one Susz file: BINDING holds the
   SHA-256 of that file's bytes, and the trailer its constant, declaration
   and name counts. `carry` and a checker using carried outcomes MUST hash
   the Susz file and refuse the pair if the hash differs. Canonical packers write the same
   bytes for the same export (Susz rule 5), so the hash names the export,
   and the ids in the Kompot file are that file's ids.
   The hash MUST name the bytes the run used. A run that writes a Kompot
   file, or reports a result that used one, **pins** each file it binds:
   the Susz file(s), and its own executable (PRODUCER's `build`). It takes
   the file's identity (device, inode), length, modification and change
   times and SHA-256 before it reads the file, reads only the file it
   opened (never the path again: a reader that can only open paths, as
   Pestka's runtime, is given `/dev/fd/N`, or `/proc/self/fd/N` on Linux,
   which opens the pinned file itself), and takes them again, from the
   open file and from the path, and hashes again before it writes or
   reports. If anything differs it writes nothing and fails. The
   executable pinned is the image running: `/proc/self/exe` on Linux; on
   macOS the file at the executable's path, which must be the file (device
   and inode) the system mapped the running code from. This catches a
   write in place (a shared mapping's too: the bytes or the times
   change), a truncation and a file renamed over the path, even one
   renamed away and back (a rename sets the change time), a path whose
   symlink or directory is switched to another file and back (the run
   read the pinned file, not the other), and an executable replaced
   between `exec` and its pin.

   Stated limits, which pinning does not catch:
   - a write that puts back the very bytes it changed before the second
     hash without the system stamping a new modification time (a page of
     a shared mapping the system never marks dirty);
   - times set back: a change time put back takes setting the system
     clock back (root);
   - off unix (Windows) the stamp is weaker: no device and inode, the
     creation time for the change time; no path to the pinned file is
     given; and the executable is pinned by the path the system reports,
     so a file put there between `exec` and the pin is not caught;
   - the PRODUCER `builtins` check compares names, not behaviour: a build
     that treats a listed name differently is told apart only by `build`
     (its executable's hash), and a name it looks up but does not list is
     a bug the trap can find, not the comparison.
2. A Kompot file never changes the verdict of a full check of its Susz
   file. A full check ignores Kompot, as it ignores INDEX.
3. **Trust.** A kernel trusts carried outcomes only in a Kompot file its
   own build wrote, or that the user's `carry` derived from such a file,
   and that never left the user's machines. This is an
   assumption about where the file came from; nothing in the file proves
   it. A downloaded file, or one another kernel or build wrote, is not
   used. So two kernels remain two independent checks.
4. **Inputs.** Carrying is only between exports the user made from sources
   they trust. An export of untrusted origin is always checked in full.
5. A result that uses carried outcomes is a different kind of result from
   a full check: `accepted (N checked, M carried from <hash>)`. It is never
   reported as `accepted`, never published as a kernel's result, and every
   announced number comes from a full check.
6. Only `accepted` (outcome 1, or 5 from an earlier carry) is carried.
7. A carried `accepted` means: an accepting check of the same declaration
   content, by the same build, depended on nothing that changed. It does
   not promise that a full run under the same limits would not decline.
8. A reader checks the file's structure (section 2.1). The traces' content
   is trusted as rule 3 says; it cannot be re-derived without redoing the
   work.
9. Kompot files have no canonical bytes: a trace may list more than it
   must, and which declarations decline or are cancelled depends on the
   run's limits.

## 2. Layout

The primitives of Susz section 3. The layout of Susz section 4, with its
own magics, section ids and counts:

```
file      = header body trailer
header    = magic major:u16=0 reserved:u16=0 reserved:u32=0      ; 16 bytes
magic     = 4B 4F 4D 50 0D 0A 1A 0A                              ; "KOMP\r\n\x1a\n"
trailer   = counts directory trailer-length:u32 end-magic
counts    = consts:u32 decls:u32 names:u32 reserved:u32=0        ; 16 bytes, as in Susz
end-magic = 50 4D 4F 4B                                          ; "PMOK"
```

`directory`, `entry`, tiling, section order (any), must-understand and
`trailer-length` are as in Susz section 4; since counts is 16 bytes as in
Susz, `trailer-length` is again 16 + 4 + 24n + 8 for n sections. The counts
MUST equal the bound Susz file's constants, declarations and names (names
including id 0), and MUST satisfy decls ≤ consts < names.

| id | name | must-understand | required | content |
| --- | --- | --- | --- | --- |
| 1 | BINDING | yes | yes | which Susz file (section 3) |
| 2 | PRODUCER | yes | yes | which build (section 3) |
| 3 | OUTCOMES | yes | yes | per declaration: its outcome (section 4) |
| 4 | TRACES | yes | yes | what each declaration read (section 6) |
| 5 | INDUCTIVE_NAMES | yes | new writers, including `carry` | empty |
| 6.. | reserved | | | as unknown Susz sections |

Since 2026-12-22 a writer MUST include INDUCTIVE_NAMES. It requires the
binder rule of section 5. A reader accepts older files without this
marker and applies the same rule to them. Extra bytes in the marker
are a `leftover` error. The 24-byte entry makes an older `carry` decline
even when neither Susz file contains a nondependent let. Otherwise
such a tool could carry a verdict by this very build across a change
of binder name in a nested occurrence. The build check alone would
then pass.

There are no private sections: what one kernel learns that another could
not check is not worth a format (section 10).

A **decl** is a Susz declaration index (Susz 5.2). A **const** is a
constant index: constants numbered in declaration order, each
declaration's constants in record order (an inductive block's types,
constructors, then recursors). A **name** is a Susz name id.

### 2.1 Errors

A reader reports the first error found, in this order: header, trailer,
directory (as in Susz: a missing required section before an unknown
must-understand one), then sections in directory order, each from its first byte,
then the checks between sections (an outcome against BINDING, an absent
index against PRODUCER's builtins), in the order OUTCOMES, TRACES. Classes,
beside those of Susz section 8 that apply to the layout (magic, reserved,
end-magic, trailer-length, truncated, section-flags, section-duplicate,
section-tiling, section-missing, varint, utf8, enum):

| class | meaning |
| --- | --- |
| decline | `major` is not 0, or a must-understand section is unknown |
| counts | counts violate decls ≤ consts < names, or do not match the Susz file |
| binding | the Susz file's SHA-256 is not BINDING's |
| leftover | bytes left in a section after its last record |
| range | a read not below consts · 4, an absent index not below the builtins' count or above 2^32 − 1 |
| order | a list that must be sorted ascending without duplicates is not |
| names | a builtin name repeated, or the anonymous name (no components) |
| flags | a flag bit that must be 0 is set |
| outcome | an outcome inconsistent with BINDING (section 4) |

## 3. BINDING and PRODUCER

```
binding   = susz-sha256:32  carried-from:32
producer  = kernel:string  version:string  build:32  settings:bytes
            workers:varint  flags:varint  builtins:names
names     = count:varint  name*
name      = count:varint  component*        ; root first, count ≥ 1
component = 0x00 string | 0x01 varint       ; by value, as Susz name records (5.1)
```

- `carried-from` is 32 zero bytes when the run that wrote the file used no
  carried outcome. `carry` sets it to the SHA-256 of the Susz file it
  carried from; a check with K' keeps K''s value, even when it sampled
  every carried declaration and the file has no outcome 5 (section 7.3).
- `build` is the SHA-256 of the kernel executable, pinned (rule 1) when
  the process starts, before it checks anything; `--drink` compares the
  pinned hash, not one taken later.
- `settings` is opaque to everyone but the producer and compared byte for
  byte; it MUST include every option and environment variable that can
  change what the kernel reads or decides.
- `workers` is the number of worker threads of the run that wrote the
  file (0: not recorded).
- `flags`: bit 0 **implicit built-ins** (section 3.1). Other bits MUST be
  0.
- `builtins` lists, by value and without duplicates, in the producer's
  order, every constant name the build looks up or matches by name
  (`Nat`, `Nat.succ`, `Nat.add`, `String.ofList`, `Quot`, `Eq`,
  `outParam`, ...). Universe parameter names a kernel makes up (`u_1`)
  are not constants and are not listed.

Carrying compares `build`, `settings`, `flags` and `builtins`, not
`workers`.

### 3.1 Implicit built-ins

A producer that does not record its built-in lookups per declaration
(Pestka resolves its known names once) sets PRODUCER's flag bit 0. Then
every trace of the file is read as if, for each name N of the list below,
it recorded N found (a read of N's `sig`) when the bound Susz file
declares N before the declaration, and N absent otherwise. A trace of such
a file MAY still list reads and absences of its own. A producer MUST NOT
set the flag if it looks up or matches by name a constant name that is
not in this list; it lists its lookups precisely instead (Gruszka).

The list (the union of what Gruszka and Pestka treat by name), 39 names:
`Nat`, `Nat.zero`, `Nat.succ`, `Nat.add`, `Nat.sub`, `Nat.mul`,
`Nat.div`, `Nat.mod`, `Nat.gcd`, `Nat.beq`, `Nat.ble`, `Nat.land`,
`Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.pow`,
`String`, `String.ofList`, `List`, `List.nil`, `List.cons`, `Char`,
`Char.ofNat`, `Bool`, `Bool.true`, `Bool.false`, `Eq`, `Eq.refl`, `Quot`,
`Quot.mk`, `Quot.lift`, `Quot.ind`, `outParam`, `semiOutParam`,
`optParam`, `autoParam`, `eagerReduce`, `dontcare`.

## 4. OUTCOMES

One byte per declaration, in declaration order:

```
outcome = enum byte
```

0 not checked, 1 accepted, 2 rejected, 3 declined, 4 cancelled, 5
carried (accepted, section 7), 6 to check (written by `carry`). Outcomes
5 and 6 occur only when `carried-from` is not zero, and 6 only in a file
`carry` wrote.

A kernel writes no Kompot file when it rejects the Susz file before
checking declarations (a structural error). A kernel reading another
input (ndjson) writes a Kompot file only when it writes the canonical Susz
file it bound it to.

## 5. Parts of a constant

A trace names parts of constants. Their equality between two Susz files
is defined here; how a tool decides it (hashes, comparing terms) is its
choice, since no hash is stored. Parts are defined on the exact encoding
of Susz 9.3 with binder names (`forallE`, `lam`, `letE`) left out only
outside inductive blocks. Binder info and `letE.nondep` always count.
Lean looks up nested occurrences by exact equality (Susz Appendix F).
Keep binder names throughout each block, even with `numNested = 0`.
The count needs checking and another block may copy the constructors.
A shared expression can therefore need two hashes. Both trace carry
and static keys use this rule. Use a carry tool implementing Appendix F
with a kernel that distinguishes binder names in nested occurrences.

- `sig`: the constant's 9.3 encoding with the `value` field and the
  `hints` field left out. For a member of an inductive block it is the
  whole block's encoding (types, constructors and recursors in order, rules
  included), so a change to any member changes the `sig` of all of them.
  For a quotient it includes the quotient kind; for an axiom and an opaque
  the unsafe flag; for a definition its safety.
- `value`: the value expression of a definition, theorem or opaque, by its
  9.3 encoding. For a constant without a value it is empty; reading it is
  allowed and compares equal only to empty.
- `hints`: a definition's hints as encoded in 9.3. Kept apart from `sig`
  because a height changes whenever any definition below it changes.

Equal parts are equal 9.3 encodings of the terms they reach, subject to
the binder rule above. A tool MAY
hash a natural number literal by any injective encoding of its value
(susz hashes its little-endian digits), since that gives the same
equality. Constants are matched between two Susz files by name, compared
by value.

Outside inductive blocks a kernel may still see binder names. Gruszka keeps its term nodes 1:1 with MAIN ids, and MAIN ids tell apart terms that differ only in binder names. A renaming can then change which terms share a node, and so which reads a check makes, without changing any part. A carried trace may then miss a read the new check makes; the trap fails closed on it (a false alarm, the declaration checked again), and no verdict is wrong.

## 6. TRACES

One record per declaration, in declaration order:

```
trace  = flags:varint  reads:list  absent:list
list   = count:varint  varint*
```

- `flags`: bit 0 **uncarryable**, bit 1 **recheck**, bit 2 **untraced**.
  Other bits MUST be 0.
- **reads**: entries `const << 2 | part`, part 0 `sig`, 1 `value`, 2
  `hints` (3 is invalid), as a u64. Sorted ascending, no duplicates,
  written as differences: the first from 0, each next from the one before
  (so every difference after the first is at least 1). A kernel records
  every `value` and `hints` it opens, and the `sig` of every built-in it
  finds (below). It does not record other `sig` reads: they are derived
  (section 6.1). A read of `value` or `hints` is a read of that part and
  `sig`; listing `sig` too is allowed, and so is listing any `sig` that is
  in the closure. A read of a constant D itself declares is allowed and
  ignored (D's own parts are compared whole, section 7).
- **absent**: indexes into PRODUCER's `builtins`, sorted ascending, no
  duplicates: the built-in names the check of D looked up and did not find
  declared before D.

A record of a declaration whose outcome is not 1 or 5 MAY be empty and
MAY have any valid flags; it is never carried.

**Held terms.** A check holds a term it took from D's own records, from a
`value` it opened, or from the `sig` of a constant it reached, and every
term it builds from held terms. A name taken from a held term needs no
record: its constant's `sig` is in the closure. A name the kernel makes up
itself is a lookup of a built-in.

**Built-ins.** Every lookup of a built-in name not taken from a held term
(Gruszka: `Nat` as a literal's type, `Bool.true` from `Nat.beq`,
`String.ofList` from a string literal, `Eq` in the quotient's types, the
annotations an inductive's check strips) counts for the declaration being
checked when it happens: found, it is a read of that constant's `sig` (its
`value` too when the kernel computes with its definition), whatever the
kernel then decides, including "this is not the built-in I know" (a
`Nat.zero` with universe parameters); not found, the name goes in D's
absent list. A kernel MUST NOT look a built-in up once and use the answer
for later declarations without recording it in each of their traces, or
setting PRODUCER's implicit built-ins (section 3.1). A rule that fires on
a held constant because of its name (Gruszka: `Nat.zero` as a literal)
reads that constant's `sig`, which the closure holds; a kernel MAY record
it.

**Uncarryable** (bit 0). Set when the check used work done for another
declaration: a fact stamped with another declaration (Gruszka:
`Shared.checked`, the open facts of earlier declarations, `eqp`, `peq`),
a session continued from another declaration, or a derived table whose
provenance is unknown. A kernel MUST set it whenever a check used such
work, in every mode. Major 0 has no edges to other declarations, so a
kernel writing a Kompot file checks every declaration without untracked
work of other declarations: no facts of other declarations, persistent
tables only with provenance or emptied. A kernel that finds, while
writing, an accepted declaration with this flag set has broken that rule:
it MUST write no file and fail. `--brew` always means that (section 9).
Sharing facts between declarations made 98.8–100 % of declarations on
eight CFSG slices uncarryable (section 10).

**Recheck** (bit 1). The producer chose not to carry this declaration by
its trace (Pestka: inductive and quotient blocks, a derivation whose reads
were lost). Neither layer carries it (section 7.1: a trap could not audit
it), and it is not an error: a kernel writing a file MUST NOT fail because
of it, whatever the outcome.

**Untraced** (bit 2). The record has no trace: its absent list MUST be
empty (class `flags`). Only the static key can carry the declaration.
`carry` sets it on the declarations the static key carried, with no
reads; the trap of a sample makes their Merkle closure visible, derived
by the reader of the sample (sections 7.1, 7.3). A reader ignores reads
an untraced record lists (an older `carry` listed the closure there):
they are never a trace a later `carry` uses. A producer that writes no
traces sets it on every record, with no reads (and sets no other flag),
and its files carry by the static key alone.

Uncarryable concerns the trace only: the static key does not depend on
what a check did, so it does not stop it. Recheck stops both layers.

**Derived tables.** A value a kernel computes and keeps across
declarations, keyed by a constant (Gruszka: `nat_op`, `rec_major`,
`rec_rules_held`, per-constant shapes, `prop_positions`), carries its
provenance: what the computation that made it recorded, value and hints
reads, built-in lookups, absences and the uncarryable flag. Using it adds
that provenance to the trace of the declaration that uses it. Its `sig`
reads need no provenance when the key is a constant the using check holds:
the computation's held terms are then held by the user, and in its
closure. A table without provenance is emptied before each traced
declaration, or makes its users uncarryable. A table keyed by the content
of a term or a level, not by a constant, needs no provenance only when its
value is a function of the key alone: level substitutions by parameter
list qualify, and reading them MUST NOT be recorded as a read of whatever
constant first filled them. A cache of checked or reduced terms does not
qualify, since checking an unchanged term can depend on a constant's
value: it needs provenance or is emptied before each traced declaration.

A trace MUST be a superset of what the accepting check depended on,
together with its closure. It is guaranteed by construction (section
8.1), and tested (section 8.2). Reads are only appended, never undone by
a rollback, a retry or a failed attempt.

### 6.1 The signature closure

The **names of a record** are the names in its terms (every `const` node
and every `proj` structure name) and in its name fields (a constructor's
`induct`, an inductive type's `ctors` and `all`, a recursor's `all`, a
rule's `ctor`). The `all` lists of definitions, theorems and opaques are
not among them: no kernel reads them.

The **sig names** of a declaration are the names of its records but for
values: an axiom's, definition's, theorem's or opaque's type, a
quotient's type, and for an inductive block every record of the block
(types, constructors, recursors with their rules). The **value names** of
a constant are the names in its value (its proof block included).

The closure C(D) of declaration D of S, under trace T, is the smallest set
of names that holds:

1. every name of D's own records, values and proof block included;
2. the name of every constant T lists a read of, and, when PRODUCER has
   implicit built-ins, every name of section 3.1's list that S declares
   before D;
3. every value name of every constant T lists a `value` read of;
4. for every name in it that S declares, the sig names of the declaration
   that declares it (for a member of an inductive block, the whole block;
   the inductive of a recursor's major premise is named in its type, so a
   recursor's rules as a kernel uses them are covered),

less the names D itself declares. It over-approximates what a check can
hold: it does not follow which branch a check took. `carry` compares the
`sig` of every name in C(D); a trap makes the constants of C(D) visible
(section 8.2). Since a member's `sig` is its whole block, C(D) can be
written as one `sig` read per declaration: of the declaration's first
constant.

**Fail closed.** A name in C(D), or a listed read, that S does not declare
before D (not declared at all, or declared after D) has no `sig` in S to
compare: a later export may declare it and change what the check finds
without changing any part compared. D is then not carried (section 7.1,
condition 4).

## 7. Carrying to a new export

Two steps. `susz kompot carry S K S' K'` (in the susz crate, no kernel)
and then the kernel's check of S' with K'.

### 7.1 carry

`carry` reads S, K and S' with all the checks of Susz section 8 (the
declaration failures included, such as Rule P) and of section 2.1, and
refuses on any error. The entry of declaration D
carries to the declaration D' of S' whose first constant has D's first
name; if there is none, D is gone. K MUST be bound to S (rule 1).

D carries **by its trace** iff all of these hold:

1. K is bound to S (rule 1).
2. D's outcome is 1 or 5, and D is neither uncarryable, recheck nor
   untraced.
3. D' declares the same names in the same order, and every constant D
   declares has the same `sig`, `value` and `hints` in D'. Its own hints
   count: an unsafe or partial definition unfolds itself.
4. Every name in C(D) (section 6.1), and every constant D's trace lists a
   read of, is declared before D in S (fail closed).
5. For every listed read of D, and for the `sig` of every name in C(D),
   the constant of the same name exists in S', is declared before D', and
   the parts read are equal. A name that S' does not declare before D'
   fails this, whether or not S declared it.
6. No name in D's absent list, and with implicit built-ins no name of
   section 3.1's list that S does not declare before D, is declared before
   D' in S'.
7. S and S' agree on everything outside the declarations' records that
   can change a verdict: major 0 requires both to have FLAGS or neither,
   and both NOREFL or neither. BYTEARRAY permits an expression tag whose
   meaning is fixed by the record itself. It selects no kernel rules.

Else D carries **by its static key** iff all of these hold:

1. D's outcome is 1 or 5, and D is not recheck: a check its producer
   marked so (Pestka: a derivation that swallowed a failure) is not one a
   trap can audit (section 7.3), and every carried declaration must be.
2. D is a definition, a theorem (in MAIN or with a proof block) or an
   opaque: an axiom, a quotient or an inductive block is never carried by
   its key.
3. Condition 7 above holds.
4. D has a static key in S, D' has one in S' (section 7.2), and they are
   equal.

Else D is not carried. So Kompot carries every declaration the static key
alone would carry, and every declaration draft 9's traces would carry.

`carry` writes K' bound to S' with `carried-from` = S's hash, PRODUCER
copied from K, outcome 5 for carried declarations and 6 for the others.
A trace carried by the trace layer is D's listed reads and absences,
renumbered to S' ids by name; carrying K' again derives the same closure
from them. A declaration carried by its static key gets a record with the
untraced flag and no reads; carrying K' again carries it by its key
alone. The other traces are empty; flags are 0.

The closures are not written into K': the **allow-list** of a carried
declaration D' of S', what the trap of a sample makes visible (sections
7.3, 8.2), is derived from S' and K' by the reader of the sample (susz:
`allow::Allow`, the one implementation both kernels use; it walks only
the declarations the sample reaches, by the names of their records that
a `Source` gives: the kernel's own loaded terms, or MAIN read again):

- carried by its trace: the listed reads of its record, and its closure,
  C(D) of section 6.1 taken in S' with those reads: a `sig` read of the
  first constant of every declaration of S' before D' that declares a
  name of it, but D' itself. Since every such `sig`, and every value read,
  is equal in S and S' (conditions 3 and 5), it is the closure `carry`
  compared.
- carried by its static key (untraced): its **Merkle closure**: every
  declaration of S' its key reaches (section 7.2: the names of the
  records, of the sig names only through an opaque's sig key, and the
  declarations of the implied names), but D' itself, by a `sig` read of
  its first constant; and of D' and of every declaration reached by its
  key, not by a sig key, a `value` and a `hints` read of each constant
  (empty parts included: the key covers them, and a kernel may open them,
  as Gruszka opens a recursor's).

The reader of the sample derives it from the names of S''s records,
only for the declarations its sample reaches, once per check and only
when the sample is not empty; it builds no parts.

`carry` pins S and S' (rule 1) before it reads them and verifies the
pins before it writes K'.

### 7.2 The static key

The static key of a declaration is a SHA-256 over its own parts and the
static keys of every declaration its records name, values included, so
two equal keys mean equal content all the way down the dependencies. It
needs no trace and no kernel: `carry` computes it for every declaration of
S and of S', in file order. Like the parts (section 5) it is defined on
Susz 9.3 with the binder rule of section 5.

**Names.** The names of a declaration's records, its sig names and its
value names, are those of section 6.1 (the `all` lists of definitions,
theorems and opaques left out), each mapped to the declaration that
declares it.

**Implied references.** A kernel makes up some names itself: they are not
taken from a term it holds. Each such name is an implied reference of the
declaration whose records hold the term that makes the kernel make it up,
the **trigger**. The table covers Gruszka and Pestka and the literal
projections of Lean 4.38 (Susz A.9).

| trigger in the records | implied names |
| --- | --- |
| a Nat literal | `Nat`, `Nat.zero`, `Nat.succ` |
| a String literal | `String`, `String.ofList`, `Char`, `Char.ofNat` and the ByteArray literal's |
| a constant named `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.gcd`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight` or `Nat.pow` | the Nat literal's |
| a constant named `Nat.beq` or `Nat.ble` | `Bool`, `Bool.true`, `Bool.false`, and the Nat literal's |
| a quotient declaration | `Eq` |
| a constant named `Nat.zero` or `Nat.succ` | the Nat literal's |
| a constant named `String.ofList` | the String literal's |
| a ByteArray literal | `ByteArray`, `Array`, `Array.mk`, `UInt8`, `UInt8.ofNat`, `List`, `List.nil`, `List.cons` and the Nat literal's |

Lean 4.38 can project a String literal to a ByteArray literal without
an explicit byte array in the file. The String row covers both this
projection and earlier kernels' expansions. The new row and the expanded
String set change the static key tag. Susz stores none of these keys.

Names a kernel compares only with names of terms it holds have no entry:
`eagerReduce`, `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, `dontcare`, the
annotations an inductive type's check strips (`outParam`, `semiOutParam`,
`optParam`, `autoParam`). Their constant, when a check reaches it, is a
name of a record the key already covers. `Eq.refl` is looked up only in
the check of a quotient declaration, which the key never carries (and is
declared with `Eq`). A held constant a kernel recognizes by name and
turns into a literal (a Nat operation or decision, `Nat.zero`,
`Nat.succ`, `String.ofList`) is a trigger: the literal's names are made
up. A new kernel that makes up another name MUST add a row; each row's
trigger label and the implied names it makes up are hashed into every key
(the **tag**, below), so a new table gives new keys and carries nothing
across.

**Bound to the kernels.** `carry` uses the static layer only when every
name of PRODUCER's `builtins` is one the table knows: a name it makes up
(the implied names), a trigger's name (the Nat operations and decisions,
`Nat.zero`, `Nat.succ`, `String.ofList`) or one of the names above that a
kernel only compares with held names or looks up for a declaration the
key never carries. A producer that lists any other name may make up a
name the table does not know; none of its declarations is carried by the
key. (A producer with implicit built-ins lists section 3.1's names, all
of which the table knows.)

**Definition.** The tag is SHA-256 of the version line `susz kompot static
key 0` and, row by row, each trigger's label with the implied names it
makes up. The names a trigger stands for (`NAT_OPS`, `NAT_DECISIONS`,
`NAT_CTORS`, `STR_CTORS` in `statickey.rs`) are not hashed: changing them
needs a new version line. For a declaration D of a file, in
file order:

- `own(D)`: for each constant of D in record order, the node hashes (9.3)
  of its name, `sig`, `value` (empty for none) and `hints`, as section 5
  defines the parts; with the **sig only** variant, `value` left out.
- `deps(D)`: for every name of D's records (sig and value names; for sig
  only, the sig names) declared by a declaration E other than D: the
  **sig key** of E if E is an opaque, its key otherwise. Sorted, without
  duplicates. No kernel unfolds an opaque, so a declaration naming one
  depends on its `sig` only. A theorem is unfolded and counts whole.
- `implied(D)`: the implied names of the triggers in D's records (for sig
  only, of the records of its sig names), in the order of the table's
  names (`Nat`, `Nat.zero`, `Nat.succ`, `String`, `String.ofList`, `List`,
  `List.nil`, `List.cons`, `Char`, `Char.ofNat`, `Bool`, `Bool.true`,
  `Bool.false`, `Eq`, `ByteArray`, `Array`, `Array.mk`, `UInt8`, `UInt8.ofNat`),
  each its index and either ABSENT, when the file
  declares it nowhere, SELF, when D declares it (the Nat block names
  `Nat.zero`: own(D) covers it), or the key of the declaration that
  declares it (its sig key for an opaque).

key(D) = SHA-256(tag ‖ 01 ‖ own(D) ‖ deps(D) ‖ implied(D)), and for an
opaque its sig key = SHA-256(tag ‖ 02 ‖ own sig only ‖ deps sig only ‖
implied sig only), each list with its length. D has **no key**, and is
never carried by it, when any name of its records is not declared before
it (not at all, or at or after D), when an implied name is declared after
D, or when a declaration it depends on has no key. This fails
closed on order: a name a later export declares before D' gives D' a key
different from D's, or none.

The keys are full SHA-256 (32 bytes) at every level; only the leaves are
the 16-byte node hashes of 9.3, which define equal parts for the traces
as well.

**What it assumes.** A kernel's verdict on D is a function of D's records,
of the records of every declaration a check of D can reach by a name it
holds, of the declarations it looks up by an implied name (or their
absence), and of the build, its settings and the file's flavour (FLAGS,
NOREFL). Work shared with other declarations (uncarryable) does not
break it: that work is about terms whose names are in the closure. The
trigger table is tested against the traces (section 8.2).

**Prior art.** nano-lean's `--cache` (github.com/sdiehl/nano-lean, read
at 5c8a523, `src/cache/key.rs`) keys a definition, theorem or opaque by a
hash of its unit and the keys of every unit it references, and carries an
accepted verdict on an equal key. Kompot's key is the same idea, with
these differences: it is defined on the exact encoding of Susz 9.3, not on
an in-memory term store; names a kernel makes up are implied references
of the declaration that triggers them, not one key over every built-in of
the environment (a whole-environment key carried nothing on McertP_Ly,
where only the unrelated `eagerReduce` was added: section 10); an opaque
is named by its sig key; the order of declarations fails closed, absent
names included; and the traces carry on top of it.

### 7.3 The check with K'

The kernel refuses K' unless it is bound to S' and PRODUCER's `build`,
`settings`, `flags` and `builtins` equal its own. It loads S' whole,
checks every declaration with outcome 6, and checks a
random sample of the carried ones (1 %, at least 20; the seed is
printed; a sample of 0 checks none and derives nothing), with the trap
of section 8.2 on: each with its allow-list (section 7.1), which the
kernel derives from S' and K' before the check: one carried by its trace
with its listed reads and its closure, one carried by its static key
(untraced) with its Merkle closure. If any of those is not accepted, or the trap fires, the run
fails, writes no Kompot file, and tells the user to run a full check. A
sample is an audit, not the guarantee. Before it reports, it verifies its
pins (rule 1).

It writes a new Kompot file bound to S', with `carried-from` kept from
K', `workers` its own, outcomes 1–4 and fresh traces for what it checked,
the sample included, and 5 with the carried traces (untraced ones
included) for the rest.

## 8. Completeness

1. **By construction.** Every read of another constant goes through
   accessors that record it (a value, hints, a built-in found) or that a
   trap can check (a `sig`, derived by the closure): a newtype over the
   constants table with private fields, so a read that bypasses it does
   not compile. Every
   derived table records provenance or is emptied (section 6). This is
   the guarantee.
2. **Empirical tests**, before traces are used on a corpus:
   - trap test: check D with every read outside its carried trace made
     to fail (a value or hints outside it traps, a constant outside it is
     invisible); D MUST be accepted again. What it allows is the carried
     trace's allow-list, its closure derived by the reader of the sample
     (section 7.1): a `sig` read of one
     constant of a declaration makes the whole declaration visible (a
     block's members share their `sig`), and only listed `value` and
     `hints` reads may be opened. A built-in the trap hides fails the
     trap; it is not recorded as absent. The trap tests the path of the
     new check, which can differ from the first; a failure is still a
     failure.
   - mutation tests: for parts in and out of D's carried allow-list
     (closure derived as for the trap), a mutated S' with only that part changed MUST make D
     uncarried exactly when the part is in its derived allow-list. They test `carry` against the traces, not whether the
     traces are complete; only the trap tests that.
   - static key tests: on a kernel's K of S, every constant a trace of an
     accepted definition, theorem or opaque lists a read of is in its
     Merkle closure (reached by the names a key hashes, by sig key for an
     opaque, and by implied references; a `value` or `hints` read of an
     opaque reached by its sig key is a miss), and every built-in it lists
     absent is implied by a declaration of that closure. A miss means the
     trigger table or the key leaves something out.
   These find mistakes; they do not prove there are none.

## 9. Kernels

Every kernel that supports Kompot has the same two options, with this
help:

```
--brew K    write a Kompot file K: what this check read, so the next one can skip what did not change
--drink K   skip declarations K carried from an earlier check by this build (see `susz kompot carry`); the result says how many
```

They combine: `--drink K' --brew K2` checks with K' and writes K2.
`--brew` checks each declaration without untracked work of other
declarations (section 6, Uncarryable):
it costs more than a plain run where declarations share work (section
10), and a plain run writes nothing. There is no option for it apart
from `--brew`. A kernel that cannot write traces has neither option.

A declaration carried by its static key is sampled with the trap, over
its Merkle closure; one carried by its trace over its listed reads and
closure. Both are derived by the reader of the sample, the kernel, with
susz's `allow::Allow` (section 7.1), once per check and only when the
sample is not empty, over the declarations the sample reaches; `--kompot-sample 0` samples nothing.

Gruszka has both options in every build: its checker is compiled twice,
as two crates, and a plain run uses the one whose tracer does nothing, so
it pays nothing for Kompot. The constants table is a newtype whose rows
are reached only through a recorder; values and hints are sealed and
opened only with one; the compiler found seven value reads outside
`decl_value`. The recorder keeps value and hints opens and the built-in
lookups (its own PRODUCER list, implicit built-ins off); a `sig` read is
not recorded, only checked against the trap. Under `--brew` each
declaration has its own session: no `Shared.checked`, `eqp` and
persistent tables emptied.

Pestka sets implicit built-ins (its known names are resolved once, not
per declaration) and marks recheck what it chooses not to carry:
inductive and quotient blocks, and derivations that lost their reads.
Its runtime reads files by path, so with `--brew` and `--drink` it reads
the Susz file only through the path its host gives after pinning it
(`/dev/fd/N`, rule 1), the signature sniff included. Under the trap a
constant looked up and not visible that a plain check would have found
fails the trap (flag 256) where the checker goes on with its state after
the lookup: unfolding, the machine's head, a step at levels, the quotient
rules; lookups inside helpers that give back no state (a structure's
constructor, a projection's fields, a literal's type) return nothing and
are not flagged, and are covered only by the closure: their names come
from visible declarations' records or are built-ins, which every trace
reads.

Comparisons (Arena, the basket) are always reported without Kompot.

## 10. Measured, and before freezing TRACES

Gruszka 0.2.8 (dd60494) with TRACES (b862c57), susz 5909454, two
workers, each declaration on its own, slices of CFSG 5437cdc carried to the same slices of
965a077. Every run accepted. "Carried" is by count of the old slice and by
the wall time those declarations took in the old check; "checked" counts
the sample in brackets. Walls include about 0.57 s of process start and
measurement.

| slice | declarations old → new | carried | of the wall | checked (sample) | full check | with K' |
| --- | --- | --- | --- | --- | --- | --- |
| lcomm | 710 → 710 | 100 % | 100 % | 20 (20) | 2.18 s, 39.2 G | 0.60 s, 0.11 G |
| max3 | 5,446 → 5,446 | 100 % | 100 % | 54 (54) | 9.49 s, 72.6 G | 0.59 s, 0.16 G |
| u52 | 13,856 → 13,786 | 88.0 % | 99.7 % | 1,719 (121) | 12.78 s, 209.8 G | 0.59 s, 1.27 G |
| j3syl | 136,769 → 136,744 | 98.5 % | 99.1 % | 3,434 (1,346) | 51.65 s, 1,122 G | 1.65 s, 20.5 G |
| ch40261 | 587 → 587 | 98.3 % | 0.2 % | 30 (20) | 5.84 s, 59.6 G | 5.86 s, 62.7 G |
| kmgen | 1,769 → 1,769 | 99.3 % | 0.2 % | 32 (20) | 10.59 s, 138.5 G | 10.61 s, 147.5 G |
| MatCert_J4Fix | 2,632 → 2,839 | 89.9 % | 0.5 % | 312 (25) | 7.94 s, 96.8 G | 8.51 s, 107.2 G |
| McertP_Ly | 2,218 → 6,319 | 34 % | 2.8 % | 4,170 (21) | 4.82 s, 117.7 G | 5.36 s, 120.8 G |

In ch40261 and kmgen the one heavy declaration changed, and the run with
K' costs 5–6 % more instructions than a full check. The last two pairs
start from slices of an older export (11-18), not 5437cdc: little
carries, and with K' they lose. `carry` itself took 0.00–1.5 s. With
declarations sharing work (Gruszka's session 1), 98.8–100 % were
uncarryable; each on its own, none.

Tracing costs 5.5–13 % instructions and 0–10 % wall. Tracing off, against
dd60494 (Init and j3syl, two workers): a build without the feature
+0.2 % instructions, a build with it +0.9–2.0 %; wall and RSS within
noise.

The trap passed on every carried declaration of five slices checked in
context (dJmod 342, lcomm 710, kmgen 1,757, max3 5,446, ch40261 577), and
on 20 declarations of four more. A K' whose carried traces were emptied
made the check fail at the trap and write no file. Mutation tests (600
mutations, 278,800 pairs, logs kept) found no mismatch between `carry`
and the traces.

Draft 9, signature reads by closure (2026-12-05, Gruszka 0eaf028, susz
874daec, two workers, the same eight pairs). Kernels record no `sig`
read but the built-ins found; `carry` derives the rest. Carried is
against the draft 8 traces, which listed every `sig` read; K is the brewed
file, K' the carried one with its closure written, and without it
(`--no-closure` then, for comparison; the default since 2026-12-07,
section 10 at the end):

| slice | carried, draft 8 | carried, draft 9 | K | K' | K' without closure |
| --- | --- | --- | --- | --- | --- |
| ch40261 | 577 | 574 | 8.0 kB | 13.2 kB | 7.5 kB |
| lcomm | 710 | 710 | 27.0 kB | 38.2 kB | 27.0 kB |
| kmgen | 1,757 | 1,754 | 36.4 kB | 67.4 kB | 35.1 kB |
| max3 | 5,446 | 5,446 | 245.7 kB | 445.3 kB | 245.7 kB |
| u52 | 12,188 | 11,819 | 546.4 kB | 823.4 kB | 461.1 kB |
| j3syl | 134,656 | 133,943 | 7.17 MB | 11.95 MB | 6.99 MB |
| MatCert_J4Fix | 2,552 | 2,549 | 71.6 kB | 121.9 kB | 63.5 kB |
| McertP_Ly | 2,170 | 2,167 | 43.7 kB | 99.6 kB | 56.6 kB |

The closure over-approximates: u52 loses 2.7 points by count but 0.3 of
the old wall, j3syl 0.5 points by count and 0.6 of the wall, the others
0–0.5 points; the same as susz's prototype (examples/sig_closure on
exp/sig-closure). No declaration failed closed. The written closure makes
K' 1.4–2.3 times K (j3syl 1.67, u52 1.51). `carry` took 0.89 s on j3syl
(0.12 s on u52). Validation as for draft 8: 407 adversarial vectors; the
trap on every carried declaration of five slices (dJmod 342, lcomm 710,
ch40261 574, kmgen 1,754, max3 5,446), each accepted; a K' with its
traces emptied fails at the trap and writes no file; mutation tests (200
mutations, 68,400 pairs, against K' with its closure) found no mismatch.

Not recording `sig` reads makes `--brew` cheaper: j3syl, two workers,
three rounds against b84479f, 1,252.4 G to 1,155.6 G instructions
(−7.7 %), 364.2 G to 347.7 G cycles, 53.9 s to 51.4 s, peak memory
footprint 1.66 to 1.61 GB; +5.0 % instructions over a plain run instead
of +13.8 %. The plain checker is unchanged: j3syl w2 1,100.2 G against
1,100.1 G, Mathlib w8 434.3 G against 434.0 G (three interleaved rounds,
within run-to-run spread).

Draft 10, the static key under the traces (2026-12-06, Gruszka 95c540b,
susz 357d2b1, two workers, the same eight pairs, K brewed anew). Carried
counts declarations of S. "Static key alone" is `carry` of the same K with
every record untraced (a producer without traces); McertP_Ly carried
nothing with nano-lean's whole-environment key, since S' adds
`eagerReduce`:

| slice | draft 9 | draft 10: by trace | by static key only | total | static key alone | with K' / full check |
| --- | --- | --- | --- | --- | --- | --- |
| ch40261 | 574 | 574 | 0 | 574 | 515 | 6.18 s, 60.1 G / 6.13 s, 59.1 G |
| lcomm | 710 | 710 | 0 | 710 | 636 | 0.60 s, 5.8 G / 2.30 s, 38.6 G |
| kmgen | 1,754 | 1,754 | 0 | 1,754 | 1,636 | 10.07 s, 139.4 G / 10.03 s, 137.0 G |
| max3 | 5,446 | 5,446 | 0 | 5,446 | 5,185 | 0.02 s, 0.18 G / 8.76 s, 71.5 G |
| u52 | 11,819 | 11,819 | 0 | 11,819 | 11,009 | 0.14 s, 2.2 G / 12.54 s, 206.2 G |
| j3syl | 133,943 | 133,943 | 0 | 133,943 | 132,748 | 2.01 s, 31.1 G / 51.96 s, 1,099.9 G |
| MatCert_J4Fix | 2,549 | 2,549 | 0 | 2,549 | 2,360 | 8.06 s, 98.1 G / 6.12 s, 94.9 G |
| McertP_Ly | 2,167 | 2,167 | 0 | 2,167 | 1,998 | 4.89 s, 117.8 G / 4.96 s, 116.2 G |

On these bump pairs the traces carry a superset of what the key carries:
the static layer adds nothing and costs nothing (`keys` 0.01 s on
McertP_Ly). The key alone carries 87.7–97.1 % of the declarations of S,
88–99.5 % of what the traces carry among definitions, theorems and opaques
(McertP_Ly 1,998 of 2,009, 99.45 %). It is the floor for a producer
without traces, and it holds where a trace is lost. Static key misses
against Gruszka's traces (section 8.2): none on the eight old slices,
dJmod and Mathlib (695,231 definitions, theorems and opaques, 42.6
million reads; 0 absent built-ins recorded), with the final table. A
first table that implied `Bool` from every Nat operation left Nat.add and
everything above it without a key (Prelude declares Nat.add before Bool:
97 of 587 declarations of ch40261 keyless); only `Nat.beq` and `Nat.ble`
give a Bool.

Gruszka with a K' carried by the key alone (every carried declaration
untraced, sampled plainly): accepted on lcomm, max3, u52, McertP_Ly and
j3syl with the default sample, and with every carried declaration in the
sample (636, 5,185, 11,009, 1,998: all accepted, as a full check); its
K2, mixed (traces for what it checked, untraced for the rest), carried
again to the same file carries 100 % on all five. Validation as for draft
9 with build 95c540b: 407 adversarial vectors; the trap on every carried
declaration of six slices (dJmod 342, lcomm 710, ch40261 574, kmgen
1,754, max3 5,446, McertP_Ly 2,167), each accepted; a K' with its traces
emptied fails at the trap and writes no file; mutation tests (200
mutations, 68,400 pairs) found no mismatch. The plain checker is
unchanged: j3syl w2, three interleaved rounds, 1,099.2 G against 1,099.3 G
instructions, 51.4 s against 51.7 s.

Dropped after measuring (2026-12-04, logs in pestka-experiments/g028):

- **COSTS and scheduling heaviest first.** Ordering a run by the costs of
  an earlier one: Gruszka Mathlib w8 +29 % instructions, +40 % wall; FLT
  +13 % instructions, +17 % wall, 10 GB against 6.9 GB. Pestka Mathlib
  w8 +32 % instructions, +35–41 % wall; j3syl +18 %, u52 +15 %. Small
  wins on a few CFSG slices (kmgen 10.1 s to 6.1 s) do not pay for that.
  Without a use, costs are not kept in the file.
- **Strategy hints** (which strategy decided a conversion, keyed by head
  pair, shared between kernels). Gruszka loses 0.3–1.3 % of work in losing
  race rounds on CFSG slices and 0.6 % on Mathlib; the winner is almost a
  function of the head pair, so a kernel learns it within a run; a file
  could add at most 0.18 %. The one large loss (max3, 93 %) was a Gruszka
  fix, not a hint.

Before freezing:

1. A full CFSG pair: carry and check with K' against a full check, wall
   and RAM, at 64 workers.
2. Whether provenance for shared tables is worth it, against the cost of
   checking each declaration on its own under `--brew` (Pestka: Init
   +85–130 %, Mathlib +49 % instructions; CFSG slices +0.1–1 %).
3. Edges (a later major): an edge from D to the declaration E whose work it
   used, carried only when E' is declared before D' and itself carries.

**Review fixes (2026-12-06; susz 41f60b9, Gruszka 0f14bc0, Pestka
18d8c9b).** Carried on lcomm, max3, u52 and McertP_Ly as before: Gruszka
710, 5,446, 11,819 and 2,167; Pestka 637, 5,187 (one fewer: a recheck
theorem the static key carried before), 11,430 and 2,001. K' by the
static key alone (`carry --static-only`) drunk with every carried
declaration in the sample, each trapped over its Merkle closure: accepted
by both kernels on all four. The closure is large: 6.8 million reads on
max3 (K' 6.9 MB against 0.25 MB for K) and 9.7 million on u52 (9.9 MB).
A Susz file changed in place for 0.2 s and put back, or the executable
renamed over, during `--brew` (both kernels) or `carry` wrote nothing.
The plain checkers, 4 runs each, interleaved: Gruszka j3syl w2
instructions −0.00 %, cycles −0.5 %, wall −0.8 %, peak memory footprint
−1.1 %; Pestka Mathlib w8 instructions +0.04 %, cycles +0.3 %, wall
−0.8 %, peak memory footprint −0.2 % (noise).

**The full CFSG pair (2026-12-07; 965a077 → b78a4e2, Lean 4.35 → 4.36,
r7a.16xlarge, 64 workers).** Both kernels carried 83.55 %; 6.54 million
declarations to check. Gruszka: carry 12.5 min, check with K' 1:05:38 and
241 GB, against about 1:14 for a full check: no gain. The declarations
left to check held about 80 % of the CPU time (32 ms each against 1.7 ms
for the carried ones): CFSG's heavy certificates, which read most of Init.
Most were lost to a `sig` change (11.9 %).

**Binder names left out of the parts (same day).** Many of those `sig`
changes were binder names alone: a new Lean names hygienic binders anew
(`List.zipWith.match_1`, read by the heavy certificates of ch40261 and
kmgen, differs between Lean 4.35 and 4.36 only there). Of the 164,017
constants of Init, Std and Lean 4.35, 151,224 have equal 9.3 encodings in
4.36 and 154,793 equal kernel digests. That experiment left binder names
out everywhere. Section 5 now keeps them for inductive blocks.
Binder info stays (leaving it out too carried nothing more on the
pairs below). The slice pairs of the table above (Gruszka 74565a0, two
workers, check with K'):

| slice | full check | carried, 9.3 parts | with K' | carried, without binder names | with K' |
| --- | --- | --- | --- | --- | --- |
| lcomm | 2.84 s | 710 | 0.60 s | 710 | 0.58 s |
| max3 | 2.64 s | 5,446 | 0.59 s | 5,446 | 0.58 s |
| u52 | 12.95 s | 11,819 | 0.59 s | 12,400 | 0.59 s |
| ch40261 | 5.58 s | 574 | 5.80 s | 587 | 0.57 s |
| kmgen | 10.89 s | 1,754 | 10.51 s | 1,769 | 0.61 s |
| j3syl | 51.04 s | 133,943 | 1.68 s | 134,878 | 2.19 s |

Every run accepted. The heavy declaration of ch40261 and kmgen carries
now; how much of the full pair's 11.9 % this recovers is not measured.

**Closures out of K' (2026-12-07; susz exp/kernel-parts, Gruszka and
Pestka exp/sample-closure).** `carry` no longer writes closures into K'
(`--no-closure` is gone): a trace carried by the trace layer keeps its
listed reads, one carried by the static key an empty untraced record.
`Cx::one` derives C(D) itself on the next carry, and the closure reads
were only the trap's allow-list. The kernel that samples derives the
allow-lists (section 7.1, `allow::Allow`, one implementation for both
kernels) from the names of S''s records, once per check and only when
the sample is not empty (`--kompot-sample 0` derives nothing). Against the closures an older `carry` (8c828a8) wrote: the
derived allow-list is equal for every carried declaration on the six
pairs (lcomm, max3, u52, ch40261, kmgen, j3syl; K brewed by Gruszka and by
Pestka; by trace, and with `--static-only` by the Merkle closure, 24 runs)
and on Mathlib (702,040 declarations, 149 million reads). Every carried
declaration in the sample: accepted by both kernels; one listed value
read dropped from K' makes the run fail (Gruszka: the trap, exit 3;
Pestka: a declaration not accepted under the trap, exit 2, where some
drops let its check go on without the value for over a minute).

The first version built S''s parts and the names of all its records for
the allow-lists: 5.2 s and 1.3 GB more on Mathlib (check with K' 2.8 s
to 7.6 s), minutes on CFSG. The allow-lists are now lazy (`allow`): the
closures walk only the declarations the sample reaches (the listed
reads, the sig closure, the Merkle closure), each one's sig and value
asked once of a `Source`. Gruszka's source is its own load (the MAIN
nodes and constant rows it built; a proof block is decoded when a value
is asked), so MAIN is not read again; Pestka's host reads MAIN once more
without hashing (`FileSource`), on a thread of its own from
`Kompot.begin` on, while Pestka reads the file, when its arguments drink
with a sample that may not be empty. Equal to the old closures on the
six pairs × two kernels × trace and static key (`allow_diff` with
`FileSource`; Gruszka's source against `FileSource` for every carried
declaration with `GRUSZKA_KOMPOT_ALLOW_CHECK`) and on Mathlib.

8 workers, interleaved, two rounds (before: closures in K'):

| | K' | carry | check with K' (sample) |
| --- | --- | --- | --- |
| Gruszka, Mathlib, before | 173.6 MB | 9.3–9.5 s, 7.75–7.80 GB | 2.73–2.76 s, 2.67–2.69 GB (7,020) |
| Gruszka, Mathlib, after | 51.6 MB | 8.4 s, 7.74–7.76 GB | 2.35–2.45 s, 1.73–1.76 GB (7,020) |
| Gruszka, j3syl, before | 12.1 MB | 0.48–0.49 s, 0.50 GB | 0.62–1.25 s, 0.66–1.07 GB (1,348) |
| Gruszka, j3syl, after | 7.1 MB | 0.44–0.46 s, 0.46–0.47 GB | 0.59–1.29 s, 0.62–1.01 GB (1,348) |
| Pestka, Mathlib, before | | | 13.3 s, 5.00 GB (6,951) |
| Pestka, Mathlib, after | | | 12.0 s, 3.77–3.83 GB (6,951) |
| Pestka, j3syl, before | | | 1.17–1.19 s, 0.50 GB (1,344) |
| Pestka, j3syl, after | | | 1.11–1.13 s, 0.36–0.37 GB (1,344) |

The derivation itself takes 0.07 s on Mathlib (both kernels; Pestka's
early read of MAIN, 1.5 s, overlaps its own) and 0.01 s on j3syl. The
sample reaches 80–82 thousand of Mathlib's 1.40 million sigs and values
(5.8 %) and 13–33 thousand of j3syl's 273 thousand (5–12 %): the cost
follows the sample, not S'. A check with K' is lighter than before, as it
no longer reads 120 MB of closures. A full sample by the static key is
the heavy case: j3syl's 133,780 Merkle closures, 162 million reads, take
3.5–5.7 s, and Pestka's check of all of them (holding every list) needs
more than 12 GB.
