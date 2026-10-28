# OEIS (formal-conjectures): results

The 227 files of `FormalConjectures/OEIS` (formal-conjectures commit `12eb5ac3`), one benchmark file
each, checked with `prove_well_defined` against the tags of `WellDefinedOldMathlib`. 89026 and 105033
have only test statements and are left out, so 225 files. The main statements are the declarations
tagged `category research …` or `textbook`, 332 of them, plus 53 recursive local definitions
certified on their own: 385 checks. `wd_discharger` is plain (`wd_unfold`, `grind`); what it misses
is proved per statement in `prove_well_defined X by …`, or once per sequence in a
`well_defined_iff … if … := …` below its definition. See `Archive/benchmark/README.md` for the setup;
`status.tsv` is the last run, `triage.tsv` lists every unsolved obligation.

**302 of the 385 checks succeed** (25 of them through a `sorry` for an evidently true side
condition), **83 fail**, and **every failure is triaged** (a comment above its check).

**One statement is false because of junk** (the intended statement is plausibly true), and four
side conditions are UNRESOLVED:

| Problem | What | |
|---|---|---|
| `OeisA153330.conjecture4` | "for `m ∉ {1, 3, 6, 16}`, `#{i ≤ n : a i = m} / #{i ≤ n : a i = -m} → 1`", with `a n` the difference of consecutive Collatz step counts. For values that never occur the ratio is `0 / 0 = 0`, which does not tend to `1`: neither `2` nor `-2` occurs for `n < 3·10^5` (by the file's own `conjecture3`, `±2, ±4, ±7, ±9, …` never occur), and `-1, -3, -6, -16` never occur while `1, 3, 6, 16` occur once each, giving ratio `0`. The intended conjecture is about values that occur; the statement should assume that `-m` occurs (infinitely often). | false (`JUNK, stronger than intended`) |
| `OeisA112521.conjecture` | `a n` is `Int.toNat` of `∑ j < n, (-1)^j C(2j, j) C(2n-j-2, n-j-1)`; needs the sum `≥ 0` (true for `n < 300`, plausible as A112521 is a count; no proof at hand). | UNRESOLVED |
| `OeisA340737.a`, `.b` | the recursive numerators/denominators of fractions converging to `e`: the even-step value `c₁ x(n-1) - x(n-2) - c₂ x(n-3)` must be `≥ 0` (true for `n < 3000`; no proof at hand). | UNRESOLVED |
| `OeisA289411.a_symm` | `a n` is `toNat` of partial sums of `sign(s(5k) - s(k))`, which the docstring says are `≥ 0` (true for `n < 3·10^6`); if one were negative, the clipping could change whether the symmetry holds. | UNRESOLVED |

## Summary

| Outcome | Checks |
|---|---|
| certified by `wd_discharger` alone | 161 |
| certified with the named tactics of `Archive/WellDefinedOldBenchmark.lean` (`wd_erdos`) | 4 |
| certified with a hand proof, in `prove_well_defined … by` or in a `well_defined_iff` of a sequence | 112 |
| certified with a `sorry` (evidently true side condition, reason in the file) | 25 |
| **certified in total** | **302** |
| `junk, benign`: junk only at degenerate values, in limits, or coinciding with the intended value | 70 |
| `junk, self-refuting`: the junk value falsifies the hypothesis or conjunct containing it | 7 |
| `junk, benign (excluding)`: the junk value excludes a degenerate case the problem excludes too | 1 |
| `JUNK, stronger than intended` (table above) | 1 |
| `UNRESOLVED` (table above) | 4 |
| **failing in total** | **83** |

The main pattern: 107 of the 223 obligations of the first run were the predicate `a.WellDefinedAt n`
of the file's own sequence (`Nat.find`, `Nat.nth`, `sInf` of sets that need to be nonempty or
infinite, divisions by terms). A `well_defined_iff (n : ℕ) : a n if [] := …` (or `if [c]`, e.g.
`if n ≠ 0`, `if 2 ∣ n`) below the definition certifies every statement using it: 113 such lemmas,
in 89 files.

## Typical failures

- **Floor division intended** (25 checks): the tag of `/` on `ℕ` asks for `d ∣ n`, but OEIS
  definitions often mean the floor (`n / 2`, `⌊(3/2)^k⌋` written `3^k / 2^k`, bit extraction
  `167 / 2^i`, `p_n / π(n)` as integer part), sometimes said so in the docstring.
- **Asymptotic contexts**: `log n`, `log (log n)`, division by `n` or `N` at `0`, `riemannZeta 1`
  inside `atTop` limits, `=O`, `~[atTop]`.
- **The junk value is the documented one**: `sInf ∅ = 0` as "0 if no such prime exists" (84046,
  86766, 4290, which is OEIS's own `a(0) = 0`), `Nat.minFac 1 = 1` as OEIS's `lpf(1) = 1`,
  `primeFactorsList 0 = []` giving the documented `1`.
- **The junk value is an unambiguous "none" answer**: `answer = a (sInf S)` with `S` possibly empty
  gives `a 0`, a value no real term takes (113257, 116150, 102847, 107247).
- **Truncated subtraction with the intended value**: `x (x - 1)` at `x = 0`, boundary rows of
  arrays (`T n (k - 2)` landing on the zero row), `choose (0 - 1) 0 = 1 = C(-1, 0)`.
- **Self-refuting**: `p n = sInf ∅ = 0` falsifies `(p n).Prime`; `ncard` of an infinite set is
  `0 ≠ 8`; an unbounded `liminf` in `ℝ` is `0`, not the claimed `1` or `2`; `2 ^ n - m = 0` is not
  prime.

## Sorries

25 checks rely on a `-- sorry:`, each with its reason: Green–Tao (7918), Smith's determinant
(60841), von Staudt–Clausen (46969), Bertrand (`n!` not a square, 145355), integrality of
Chebyshev's factorial ratio (211417, all 7 checks of the file) and of the Catalan–Larcombe–French
numbers (53175), Kuperberg's count of vertically symmetric ASMs (109074), every `n!` is a totient
value (55487), `n! ∣ 2^(n-1) ∏ (2^k - 1)` (91669), repunit pigeonhole (4290), harmonic-number
bounds (108211, 227582), positivity of continued-fraction denominators by a sign argument
(363347, 372761), quasi-polynomial and monotonicity facts (227582, 22030, 100474), infinitude of
the terms (108864, 110835), and a sum bound with a proof sketch (102371).

## Edits

- `-- ported:` 53 recursive definitions refused by `for body` were converted by script to
  `@[well_defined]` with a check of their own (as in Wikipedia's Gilbreath/Pell);
  `MvPolynomial.coeff` (2897) and `Nat.ordProj` (358684) after Mathlib v4.35; `IsCarmichael` is
  ambiguous with Mathlib's new `Nat.IsCarmichael` under `open Nat` (237271,
  `_root_.IsCarmichael`); test proofs that `norm_num` now closes earlier (358684).
- `-- tool:` the generator put the check of 117027 between `:=` and `by sorry`.

## Findings about the checker and the tags

1. **The tag of `/` on `ℕ`** (`d ∣ n`) is the largest source of failures here (25 checks), almost
   all intended floors. A convention for intended floor division, or a weaker tag, would remove
   this noise.
2. **Binders of `List.map`, `List.filter` and `let`-bound functions get no membership or guard
   hypothesis** (87571, 113213, 110854, 325046): obligations become `∀ i, i ≤ n`, although only
   `i ∈ List.range (k + 1)` occurs. `Finset.filter`/`image` do pass the membership. A `let` value's
   obligations are also required at the `let`, not at its guarded uses, and repeated at every use
   (325046 prints a predicate thousands of lines long).
3. **Overlapping `match` arms (F20)** again give a false obligation (105210).
4. **Untagged**: `padicValInt`, `padicValRat` (`Mathlib.NumberTheory.Padics.PadicVal.Basic` is not
   mirrored), so `padicValInt 2 0 = 0` passes silently (105751).
5. **`Nat.minFac` is tagged `n ≠ 1`**, although `minFac 1 = 1` is the usual `lpf(1) = 1` convention.
6. **A `well_defined_iff` condition cannot mention the function itself** (`p n if (p n).Prime` is
   rejected); helper theorems were used instead.
7. **A failing tactic in `prove_well_defined … by` marks every obligation ✗**;
   `all_goals try first | …` leaves only the genuine leftovers. `exact` with postponed elaboration
   (nested `by`, `exact_mod_cast`) inside `first` does not fall through.
8. Recurring leaves a named tactic could cover: `OrderBot.bddBelow _`,
   `(Set.ofPred Nat.Prime).encard = ⊤` (`Nat.infinite_setOfPred_prime`),
   `Nat.exists_infinite_primes`, `(Nat.prime_nth_prime _).two_le`,
   `Nat.nth_monotone Nat.infinite_setOfPred_prime`.
