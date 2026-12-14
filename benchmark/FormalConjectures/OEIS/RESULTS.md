# OEIS: results

The 225 files of `benchmark/FormalConjectures/OEIS/` (source, setup and markers:
`benchmark/README.md`; formal-conjectures commit `12eb5ac3`): 385 checks (332 statements and 53
recursive definitions certified on their own), and every local definition checked against its
explicit conditions where it is declared. 89026 and 105033 have only test statements and are left
out. The statements are the declarations tagged `category research …` or `textbook`.
`status.tsv` is the last run (`python3 scripts/benchmark.py run oeis`), `triage.tsv` lists every
unsolved obligation.

**312 of the 385 checks are certified, 73 fail; 4 definitions fail their own check; every
failure is triaged.** One statement is false because of junk (the intended statement is plausibly
true), and four side conditions are UNRESOLVED:

| Problem | What | |
|---|---|---|
| `OeisA153330.conjecture4` | "for `m ∉ {1, 3, 6, 16}`, `#{i ≤ n : a i = m} / #{i ≤ n : a i = -m} → 1`", with `a n` the difference of consecutive Collatz step counts. For values that never occur the ratio is `0 / 0 = 0`, which does not tend to `1`: neither `2` nor `-2` occurs for `n < 3·10^5` (by the file's own `conjecture3`, `±2, ±4, ±7, ±9, …` never occur), and `-1, -3, -6, -16` never occur while `1, 3, 6, 16` occur once each, giving ratio `0`. The intended conjecture is about values that occur; the statement should assume that `-m` occurs (infinitely often). | false (`JUNK, stronger than intended`) |
| `OeisA112521.conjecture` | `a n` is `Int.toNat` of `∑ j < n, (-1)^j C(2j, j) C(2n-j-2, n-j-1)`; needs the sum `≥ 0` (true for `n < 300`, plausible as A112521 is a count; no proof at hand). | UNRESOLVED |
| `OeisA340737.a`, `.b` | the recursive numerators/denominators of fractions converging to `e`: the even-step value `c₁ x(n-1) - x(n-2) - c₂ x(n-3)` must be `≥ 0` (true for `n < 3000`; no proof at hand). | UNRESOLVED |
| `OeisA289411.a_symm` | `a n` is `toNat` of partial sums of `sign(s(5k) - s(k))`, which the docstring says are `≥ 0` (true for `n < 3·10^6`); if one were negative, the clipping could change whether the symmetry holds. | UNRESOLVED |

## Summary

| Outcome | Checks |
|---|---|
| certified | 312 |
| `junk, benign`: junk only at degenerate values, in limits, or coinciding with the intended value | 60 |
| `junk, self-refuting`: the junk value falsifies the hypothesis or conjunct containing it | 7 |
| `junk, benign (excluding)`: the junk value excludes a degenerate case the problem excludes too | 1 |
| `JUNK, stronger than intended` (`OeisA153330.conjecture4`) | 1 |
| `UNRESOLVED` (table above) | 4 |
| **failing** | **73** |
| failing definitions (below), all `junk, benign` | 4 |

Many obligations are the conditions of the file's own sequence `a` (`Nat.find`, `Nat.nth`, `sInf`
of sets that need to be nonempty or infinite, divisions by terms). A definition's condition, or
`if []` with its proof in the `@[well_defined … by …]`, certifies every statement using it.

## Notes on the checks

The failing definitions are the ones whose junk is independent of the arguments or sits in a local
function used only at guarded arguments. It is reported once, at the definition, so the statements
using it pass.

| Definition | Junk |
|---|---|
| `OeisA110854.a` | The local `p k = prime (k - 1)` asks `1 ≤ k` at every `k`, although `a n` only uses it at `k ≥ 1`. `OeisA110854.conjecture` is certified. |
| `OeisA317940.a046644` | `a005187 e` sums `e / 2 ^ k` (intended floor); the condition `∀ e, well_defined% (a005187 e)` does not depend on the argument and is false, so it is dropped. `f_nonnegative` is certified. |
| `OeisA325046.a` | `a N` binds `R := N - n (k + 1)` before its guard; the obligation `n (k + 1) ≤ N` for every `k ≤ n ≤ N` is false for every `N ≥ 1`, so it is not a condition of `a`. `odd_a_implies_pronic` is certified. |
| `OeisA300997.a` | `half_floor m = m / 2` and `half_ceil m = (m + 1) / 2` are intended truncations. `a_succ_eq` fails for the same reason. |

- `OeisA87455.SatisfiesBenford` divides by `N` (junk only at `N = 0`, ignored by `Tendsto … atTop`);
  it is certified since `Tendsto` is tagged (below), and `OeisA87455.conjecture` too.
- A `let` value is checked at its uses, under their guards, since 2026-11-09. Before, a `let`
  before a guard gave a condition false for almost every argument (325046, 300997) and a dumped
  condition thousands of lines long.
- Generated conditions that hold for every argument (110854) are dropped. A definition's `by` block
  often needs `done` after each alternative of `first`, since an alternative that makes progress
  without closing the goal stops `first` (287616).

## Typical failures

- **Floor division intended**: the tag of `/` on `ℕ` asks for `d ∣ n`, but OEIS definitions often
  mean the floor (`n / 2`, `⌊(3/2)^k⌋` written `3^k / 2^k`, bit extraction `167 / 2^i`,
  `p_n / π(n)` as integer part), sometimes said so in the docstring.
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

The sorried checks each carry a `-- sorry:` with its reason: Green–Tao (7918), Smith's determinant
(60841), von Staudt–Clausen (46969), Bertrand (`n!` not a square, 145355), integrality of
Chebyshev's factorial ratio (211417, all 7 checks of the file) and of the Catalan–Larcombe–French
numbers (53175), Kuperberg's count of vertically symmetric ASMs (109074), every `n!` is a totient
value (55487), `n! ∣ 2^(n-1) ∏ (2^k - 1)` (91669), repunit pigeonhole (4290), harmonic-number
bounds (108211, 227582), positivity of continued-fraction denominators by a sign argument
(363347, 372761), quasi-polynomial and monotonicity facts (227582, 22030, 100474), infinitude of
the terms (108864, 110835), and a sum bound with a proof sketch (102371). Some sorries sit in the
definitions whose conditions they prove.

## Findings about the checker and the tags

1. **The tag of `/` on `ℕ`** (`d ∣ n`) is the largest source of failures here, almost all intended
   floors. A convention for intended floor division, or a weaker tag, would remove this noise.
2. **Binders of `List.map`, `List.filter` and `let`-bound functions get no membership or guard
   hypothesis** (87571, 113213, 110854, 325046): obligations become `∀ i, i ≤ n`, although only
   `i ∈ List.range (k + 1)` occurs. `Finset.filter`/`image` do pass the membership.
3. **Untagged**: `padicValInt`, `padicValRat` (`Mathlib.NumberTheory.Padics.PadicVal.Basic` is not
   mirrored), so `padicValInt 2 0 = 0` passes silently (105751).
4. **`Nat.minFac` is tagged `n ≠ 1`**, although `minFac 1 = 1` is the usual `lpf(1) = 1`
   convention.
5. A definition's condition cannot mention the function itself (`p n if (p n).Prime` is
   rejected); helper theorems were used instead.
6. A failing tactic in a `by` marks every obligation as failed; `all_goals try first | …` leaves
   only the genuine leftovers. `exact` with postponed elaboration (nested `by`, `exact_mod_cast`)
   inside `first` does not fall through.
7. Recurring leaves a named tactic could cover: `OrderBot.bddBelow _`,
   `(Set.ofPred Nat.Prime).encard = ⊤` (`Nat.infinite_setOfPred_prime`),
   `Nat.exists_infinite_primes`, `(Nat.prime_nth_prime _).two_le`,
   `Nat.nth_monotone Nat.infinite_setOfPred_prime`.

## Tagging `Filter.Tendsto` (2026-10-27)

With `Filter.Tendsto` tagged `if [∀ᶠ x in l₁, DefinedAt f x]` and the checks using
`wd_eventually`, the divisions by `n` at `n = 0` inside `Tendsto … atTop` are no longer
obligations: `OeisA105751.conjecture`, `.variants.moll_p_mod_4_eq_1`, `OeisA120424.conjecture1`,
`OeisA51293.tendsto_aReal_asymptotic` (all `junk, benign` before) and the definition
`OeisA87455.SatisfiesBenford` are certified.

## Tagging `Filter.Eventually` (2026-10-28)

`Filter.Eventually p f` is tagged `if [∀ᶠ x in f, DefinedAt p x]`, so the obligations of a
`∀ᶠ x in atTop, P x` concern large `x` only. The checks use `wd_eventually` and, before hand
proofs written for the pointwise obligations, `wd_pointwise`. Certified by this:
`OeisA111291.conjecture` (`junk, benign` before: `log x` and `x / (2 log x)` for small `x`).

## Tagging the asymptotic notations and `limsup` (2026-10-28)

`Asymptotics.IsBigO`, `IsLittleO`, `IsTheta`, `IsBigOWith` and `IsEquivalent` (`=O[`, `=o[`,
`=Θ[`, `~[`, and the `≪`/`≫` of formal-conjectures) are tagged with `∀ᶠ x in l, DefinedAt f x` for
both functions, `Filter.IsBoundedUnder`/`IsCoboundedUnder` likewise, and `limsup`/`liminf` (and
`blimsup`/`bliminf`) get the condition `∀ᶠ x in f, DefinedAt u x` before their boundedness
conditions. The checks use `wd_eventually` (and `wd_pointwise` before hand proofs). Certified by this:
`OeisA34693.a_isBigO` (`junk, benign` before: `log` and `a 0` at `n = 0, 1`).
