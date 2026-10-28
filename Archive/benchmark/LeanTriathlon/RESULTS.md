# LeanTriathlon: results

All 111 problems of LeanTriathlon (`LiveLeanTriathlonSorry/<Name>/All.lean`, commit `2aede42`), one
file each, checked with `prove_well_defined` against the tags of `WellDefinedOldMathlib` (Mathlib,
core, `FormalConjecturesForMathlib`, and the vendored support layer `LiveLeanTriathlonSorry`). See
`Archive/benchmark/README.md` for the setup and the markers; `status.tsv` is the last run.

**99 statements are certified** (`prove_well_defined` succeeds, 1 of them with a `sorry` in the
certificate of a helper definition), **12 fail**, and every failure has a comment saying why.
**No statement is made false or vacuous by a junk value**: every remaining junk instance is in a
degenerate case, guarded by the hypothesis that contains it, or changes no truth value. This is the
main difference to miniF2F (19 misformalizations among 488 statements): research-level statements
use partial operations (`sSup`, `deriv`, `tsum`, `ncard`, `/`) with their side conditions in place,
or in places where junk cannot matter (limits, asymptotics, a.e. statements).

## Summary

| Outcome | Problems |
|---|---|
| certified, discharger alone | 56 |
| certified after hand proofs, `well_defined_iff` or a named tactic | 42 |
| certified with a `sorry` (helper definition only) | 1 |
| **certified in total** | **99** |
| `junk, benign`: junk only at degenerate values that cannot matter | 7 |
| `junk, benign`, the junk value silently excludes the degenerate case | 2 |
| `self-guarding`: the guard follows only from the hypothesis that uses it | 2 |
| `order`: the guard is a later conjunct | 1 |
| **failing in total** | **12** |

## Failing statements

| Problem | Bucket | What |
|---|---|---|
| `BauerFike` | junk, benign | `⨆ i : Fin n, ‖D i i‖` at `n = 0` is `sSup ∅ = 0`, so the norm axioms demand `norm 1 = 0 = 1`; vacuous at `n = 0`, as it must be |
| `CriticalLineTheorem` | order | `riemannZeta s = 0 ∧ s.re = 1 / 2`: the guard of the pole comes second; `s = 1` fails it anyway |
| `ErdosKacTheorem` | junk, benign | `normalizedOmega n` is junk for `n ≤ 2` (`√ (log (log n))` of a negative or `0`), `card / N` at `N = 0`; finitely many terms of a limit |
| `FareySequence` | junk, benign | `FareySet` divides by `d = 0` (`0` is in the set anyway); `FareyDifference` divides by `FareyCard 0 - 1 = 0`; irrelevant for `=O[atTop]` |
| `FreimanTheorem` | junk, benign | `QuotSum ∅ = 0 / 0`; the conclusion still holds for `A = ∅` |
| `GaussLucas` | junk, benign (excluding) | `roots 0 = ∅` makes the hypothesis false for constant `p`, where the claim would fail; the informal statement presupposes `p` non-constant |
| `HardyLittlewoodTauberian` | self-guarding | the `tsum` is junk where it diverges; for `a ≥ 0`, divergence near `0⁺` contradicts `h` itself |
| `KoukoulopoulosMaynard` | junk, benign | `p / q` at `q = 0`: coprimality forces `(1, 0)`, and `|x| < f 0 / 0 = 0` keeps it out of the set; the `n = 0` summand is one term |
| `LukacsProportionSumIndependenceTheorem` | junk, benign (excluding) | `X / (X + Y)` is junk on the null set `X + Y = 0`; independence ignores null sets |
| `NagellLutzTheorem` (both) | self-guarding | `addOrderOf P` is guarded by `hx : 0 < addOrderOf P`, Mathlib's idiom for finite order |
| `StarOfDavid` | junk, benign | `n - 1`, `k - 1` truncate at `0`; the identity still holds there (`decide` for `n, k < 12`) |
| `SzemerediTheorem` | junk, benign | `|A ∩ [0, n]| / n` at `n = 0`, one term of a `limsup` |

## Refactoring the failing statements

A test of an alternative to triage. A failing statement `X` is rewritten so that nothing in it can
take a junk value, the rewrite `X.refactored` is certified by `prove_well_defined`, and Lean proves
`X.iff_refactored : type_of% X ↔ type_of% X.refactored`. The original statement, its triage
comment and its failing check stay as they were; a `-- refactored:` line points to the rewrite.

**9 of the 13 failing statements are refactored, all 9 rewrites are certified, and all 9
equivalences are proved without `sorry`.** The other 4 would need an explicit default value
(`if … then 0 else …`), which is postponed.

| Statement | Junk in the original | Rewrite | Equivalence |
|---|---|---|---|
| `critical_line` | `riemannZeta s` before its guard `s.re = 1 / 2` | conjuncts swapped | `and_comm` |
| `Complex.mem_convexHull_roots_of_mem_derivative_roots` (GaussLucas) | `roots` of `derivative p = 0` | hypothesis `derivative p ≠ 0` | `roots 0 = ∅` |
| `NagellLutz1` | `0 < addOrderOf P` (self-guarding) | `IsOfFinAddOrder P` | `addOrderOf_pos_iff` |
| `NagellLutz2` | as `NagellLutz1` | as `NagellLutz1`, using `NagellLutz1.refactored` | `addOrderOf_pos_iff`; the `choose` terms agree by proof irrelevance† |
| `koukoulopoulos_maynard` | `p / q` at `q = 0`, the `n = 0` summand | guard `0 < q` first; series from `n = 1` | set equality, `summable_nat_add_iff` |
| `Freiman` | `QuotSum ∅ = 0 / 0` | hypothesis `A.Nonempty` | for `A = ∅` an empty progression of dimension `1` |
| `bauer_fike` | `⨆ i : Fin n` at `n = 0` | `[NeZero n]` | at `n = 0` the norm axioms are contradictory |
| `starofdavid` | `n - 1`, `k - 1` truncate | `n + 1`, `k + 1` substituted | the cases `n = 0`, `k = 0` by `choose` lemmas |
| `tauberian` | `∑'` and `1 / y` at every real `y` | function on `Set.Ioi 0` along `comap val (𝓝[>] 0)`, summability for `y > 0` a hypothesis | `~[·]` transferred with `isLittleO_map`; summability from `h` by comparison (divergence at `y₀` makes the `tsum` `0` on `(0, y₀]`, contradicting `~ 1 / y`) |

† `NagellLutz2.iff_refactored` depends on `sorryAx` only through its statement, which mentions the
(sorried) proofs of `NagellLutz1` and `NagellLutz1.refactored`; its proof uses no `sorry`. All other
equivalences depend on the standard axioms only (`#print axioms`).

Not refactored (postponed: the junk would have to become an explicit default value):
`lukacs_proportion_sum_independence_iff` (`X / (X + Y)` on the null set `X + Y = 0`), `erdos_kac`
(`normalizedOmega n` for `n ≤ 2`, the ratio at `N = 0`), `farey_riemann_abs` (`n / 0` in
`FareySet`, `i / (m - 1)` at `m = 1`), `szemeredi` (the density at `n = 0`).

**Practicality.** Each rewrite and its equivalence took between a few minutes and about half an
hour; the equivalences are 1–20 lines. Patterns that rewrite cleanly: a guard that comes too late
(swap it), a hypothesis that implicitly excludes a degenerate case (state the exclusion), a
self-guarding idiom (use the intended predicate), truncated subtraction (shift the variables), and
a function that only matters on part of its domain (restrict the domain and pull back the filter).
Junk that sits inside a definition used for every argument (a density, a normalisation, a ratio
of random variables) has no such rewrite without changing the definition or introducing a default
value. The equivalence proofs are where the triage judgement is checked: the `tauberian` triage
("self-guarding") became a proof that `h` forces summability.

## Sorries

| Problem | Obligation (evidently true) |
|---|---|
| `SinkhornTheorem` | certificate of the helper `RCseq` (not used by the main statement, which passes): by induction the scalings stay positive, so the row and column sums inverted in each step are positive |

## Hand proofs and simplifications

The discharger missed true obligations in 33 problems; they are proved in `prove_well_defined … by`.
Typical ones: finiteness for `ncard`/`Nat.card` (Aztec diamond tilings, points of an elliptic
curve over a finite field, sum-free subsets, generalized progressions in `Freiman`), integrability
for `∫` (translates in `Anderson`, truncations in Kolmogorov's three-series theorem), summability
for `tsum` (`LeCam`, `JacobiFourSquare`), and arithmetic guards that need a lemma (`log (log n) > 0`
for `n ≥ 3`, `2 ∣ n - 1` for Proth numbers, `b ^ n ≤ a ^ n` in Zsigmondy). Two needed real
theorems: `Linnik` (the least prime in an arithmetic progression exists: Dirichlet's theorem,
`Nat.forall_exists_prime_gt_and_eq_mod`) and `PseudoArithmeticPeriod` (the order of `2` modulo
`2n + 1` exists: Euler's theorem).

Six definitions got a `well_defined_iff` that makes them total or simplifies them (`PMF.apply_NNReal`,
`Nat.oddPart`, `IrrationalityMeasure`, `MatrixRank`, `pol_num`, `A002326`). Five recursive
definitions got explicit conditions instead of `for body` and their own certificate (`U`,
`commFin`, `frankWolfeSeq`, `independentSum`, `RCseq`).

## Tags of the support layer

The 21 definitions of the vendored `LiveLeanTriathlonSorry` (`Archive/WellDefinedOldMathlib/LiveLeanTriathlonSorry/`)
are reviewed. One has a real condition: `LinearMap.IsPosDef T := T.IsPositive ∧ T.det ≠ 0` uses
`LinearMap.det`, which is `1` without a finite basis, so in infinite dimensions `IsPosDef` is
just `IsPositive` (condition `T.IsPositive → FiniteDimensional 𝕜 E`). Its uses in LeanTriathlon
(`BrascampLieb`) are all finite-dimensional.

## Findings about the checker and the tags

1. **Context pruning drops instance binders** (`well_defined.pruneContext`). In `BergeTheorem`
   and `BrascampLieb` the obligations need `[Fintype V]` resp. `[FiniteDimensional ℝ E]`, which
   pruning removes, so the pruned obligations are unprovable. Both files switch pruning off.
2. **Missing tag: the matrix inverse.** `A⁻¹` on matrices (`0` for singular `A`) had no tag; it
   is now tagged `IsUnit A.det` (`Mathlib.LinearAlgebra.Matrix.NonsingularInverse`). `BauerFike`
   uses it under `hV : IsUnit V.det`.
3. **Overtagging of complete lattices and `ℕ`.** `sSup`/`iSup` in `ℝ≥0∞` (a complete lattice)
   demand `Nonempty` and `BddAbove`, and `sInf` on `ℕ` demands `BddBelow`; all trivial or wrong
   for these carriers (`sSup ∅ = ⊥` is meaningful). They were provable here (`Roth`,
   `BrascampLieb`, `Linnik`, `PseudoArithmeticPeriod`).
4. **Self-guarding again** (`NagellLutz`, `HardyLittlewood`), as in miniF2F: allowing a hypothesis
   to assume itself would accept both.
5. **The runner had to learn the new error format** `error(lean.invalidField):` and the like,
   which a plain `error:` match misses; the first run counted `BergeTheorem` and
   `HeightOnePrimesUfd` (a Mathlib rename) as passing.
6. **Named tactics** (`Archive/WellDefinedOldBenchmark.lean`, called explicitly in
   `prove_well_defined … by`; `wd_discharger` itself stays `wd_unfold` and `grind`): `wd_arith` and
   `wd_lt_tactics` for instances, sums over and subsets of finite types, `0 ≤ normSq z`,
   `0 < log n`, finite ranks, also behind the predicates of `for body` definitions (13
   statements). They were discharger extensions in the first runs.
7. **Dropped obligation, fixed** (`69e9919`): an argument whose type matches the parameter only up
   to unfolding dropped its obligation. In `BrascampLieb`, the `NNReal` division in
   `loc_constant_g_of` divides by `⟨LinearMap.det …, _⟩ : {r : ℝ // 0 ≤ r}`, and `NNReal` is that
   subtype only after unfolding, so its `≠ 0` condition was missing. It holds (the operator is
   positive definite, `loc_c_PosDef`) and is now proved in the file.
