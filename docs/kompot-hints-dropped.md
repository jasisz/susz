# Kompot HINTS (proposal, 2026-12-04, dropped)

**Dropped.** Neither hints nor `--sip` (COSTS order) are in Kompot 0,
draft 8: both measured not worth it (kompot.md section 10). Kept as a
record of what was tried and why it went.

**Measured the same night (Gruszka e07e66b, STATS): strategy hints keyed
by head pair are not worth a format.** Lost work in losing race rounds is
0.3–1.3 % of ticks on j3syl, u52, MatCert, McertP and Mathlib; the winner
is almost a function of the head pair (0 % conflicts on CFSG, 5 % of races
on Mathlib), so a kernel learns it within the run; what only a file can
add is at most 0.18 %. Kept: COSTS (heaviest first) and the `compute` bit.
The one large case (max3: 93 % of ticks lost in nested races `andB =?=
Max3S.balF._f`) is a Gruszka fix, not a hint.

The proposal was a common section of Kompot (then id 5, not must-understand; id 5 is now reserved) with hints that any
Lean kernel can write and any other can use: Gruszka's for Pestka and the
other way round. Not a private section.

## Principle

Name what the check needed, not how one kernel found it. A kernel's own
strategies (Gruszka's race, Pestka's stages) are private; the choice
points they decide are not. Every Lean kernel implements definitional
equality with the same choice points (the official kernel's
`lazy_delta_reduction`, `is_def_eq_core`), and every one of them can be
named by constants, which Susz ids and `carry` already handle.

A hint only changes the order in which a kernel tries things. Without it,
or with a wrong one, the kernel MUST give the same verdict. So hints are
never trusted: any file, from any kernel, downloaded or not, may be used,
and the trust rules of Kompot section 1 do not apply. Comparisons (Arena,
the basket) are still reported without Kompot.

## Three ways to run with a Kompot file

| mode | uses | trust | result |
| --- | --- | --- | --- |
| (no option) | nothing | none | `accepted`, a full check |
| `--sip K` | COSTS order and HINTS | none: any file, any kernel, downloaded | `accepted`, a full check: every declaration checked |
| `--drink K` | carried outcomes (and hints for the rest) | own build, local (Kompot 1.3) | `accepted (N checked, M carried from <hash>)` |

Sip: take a taste of anyone's kompot and still check everything. Drink:
take what is in the glass, and you drink only your own. `--sip` is a full
check: its verdict is that of a run without Kompot, so it may be reported
as `accepted`. Its time is not the kernel's time on that corpus: Arena and
basket numbers are taken without Kompot. Writing is separate, and you brew it yourself:
`--brew K2` in any mode (a sip or a drink of the old glass while brewing the new one is fine).

## Verdicts under hints (after Fable's and Astra's reviews)

A hint can change the order, and the order can hit a limit (memory, depth,
worker tables) or find `equal` where the unhinted order gives up. So:

- a hinted attempt runs under its own small budget, and on running out the
  kernel falls back to its unchanged strategy;
- `different`, a rejection and a decline come only from unhinted work: a
  declaration rejected or declined under `--sip` is checked again without
  hints, and that is its verdict;
- with that, `--sip` gives the same accept/reject as a run without Kompot;
- a Kompot file written by a hinted run is marked as such (its COSTS and
  TRACES differ).

## What is recorded (version 2 of this proposal)

Both reviews: the unfolded set is useless (kernels unfold only the current
head, and TRACES includes reads of losing attempts), and rule counts are
not comparable between kernels. What both kernels already learn within a
run is keyed by a pair of head constants, so the common vocabulary is:

- for an unordered head pair {f, g}, or a single head f with the same head
  on both sides: what decided it, one of `args-equal`, `args-fail`
  (unfold at once), `meet` (with which head steps), `compute` (closed
  computation: ground machine from the start), and a log2 of the winning
  cost, so a kernel can skip its doubling rounds;
- aggregated over the whole file as well as per declaration, since a pair
  carries to a new export better than a declaration;
- COSTS as before: heaviest first.

## Measure before any bytes

1. Gruszka STATS build (counters exist: ticks of losing rounds, wins per
   strategy): losing work / all work on j3 slices, the CFSG walls, Mathlib.
   If small, strategy hints are dead and only COSTS and `compute` remain.
2. Same run: dump (head a, head b, winner, round, ticks). Is the winner a
   function of the head pair? Conflict rate per pair.
3. Replay with the recorded winner first: saving per declaration.
4. Pestka: the same for failed same-head arguments, failed probes, wrong
   height. Agreement between the kernels on the pairs they share.
