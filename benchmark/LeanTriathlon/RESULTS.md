# LeanTriathlon: results

All 111 problems of LeanTriathlon (`LiveLeanTriathlonSorry/<Name>/All.lean`, commit `2aede42`), one
file each, checked against the tags of `WellDefinedMathlib` (source, setup and markers:
`benchmark/README.md`; the markers include `-- port:`). `status.tsv` is the last run
(`python3 scripts/benchmark.py run leantriathlon`).

Of the 112 main statements (111 problems, `NagellLutzTheorem` has two), **99 are certified and 13
fail**; the 9 refactorings `X.refactored` are certified and their equivalences `X.iff_refactored`
compile. Definitions are checked where they are defined: **3 of the 101 definition checks fail**
(2 `order`, 1 `junk, benign`), all triaged. So 16 checks fail in total, and one problem,
`BrascampLieb`, fails although its statement is certified. No statement is made false or vacuous
by a junk value: every remaining junk instance is in a degenerate case, guarded by the hypothesis
that contains it, or changes no truth value.

## Summary

Per problem (a problem passes if every check in its file passes; `status.tsv`):

| Outcome | Problems |
|---|---|
| certified, discharger alone (and the generated `all_goals try wd_conds`) | 60 |
| certified with named tactics only (`wd_lt_tactics`, `wd_arith`, …) | 5 |
| certified after hand proofs | 32 |
| certified with a `sorry` (helper definition only) | 1 |
| **certified in total** (`pass` 97, `sorry` 1) | **98** |
| failing (`fail`) | **13** |

Per check:

| Checks | Total | Certified | Failing |
|---|---|---|---|
| main statements | 112 | 99 | 13 (`junk, benign` 7, `junk, benign` excluding 2, `self-guarding` 3, `order` 1) |
| refactored statements `X.refactored` | 9 | 9 | 0 |
| definitions (`@[well_defined …]`, recursive ones by `attribute [well_defined if …]`) | 101 | 98 | 3 (`order` 2, `junk, benign` 1) |
| **total** | **222** | **206** | **16** |

`triaged leantriathlon`: 16 failing checks (`refactored` 9, `not refactored` 4, `order` 2,
`junk, benign` 1; the first two are the statements' leading markers), none untriaged.

## Failing checks

Statements:

| Problem | Statement | Bucket | What |
|---|---|---|---|
| `BauerFike` | `bauer_fike` | junk, benign | `⨆ i : Fin n, ‖D i i‖` at `n = 0` is `sSup ∅ = 0`, so the norm axioms demand `norm 1 = 0 = 1`; vacuous at `n = 0`, as it must be |
| `CriticalLineTheorem` | `critical_line` | order | `riemannZeta s = 0 ∧ s.re = 1 / 2`: the guard of the pole comes second; `s = 1` fails it anyway |
| `ErdosKacTheorem` | `erdos_kac` | junk, benign | `normalizedOmega n` is junk for `n ≤ 2` (`√ (log (log n))` of a negative or `0`), `card / N` at `N = 0`; finitely many terms of a limit |
| `FareySequence` | `farey_riemann_abs` | junk, benign | `FareyDifference` divides by `FareyCard 0 - 1 = 0`; irrelevant for `=O[atTop]` |
| `FreimanTheorem` | `Freiman` | junk, benign | `QuotSum ∅ = 0 / 0`; the conclusion still holds for `A = ∅` |
| `GaussLucas` | `Complex.mem_convexHull_roots_of_mem_derivative_roots` | junk, benign (excluding) | `roots 0 = ∅` makes the hypothesis false for constant `p`, where the claim would fail; the informal statement presupposes `p` non-constant |
| `HardyLittlewoodTauberian` | `tauberian` | self-guarding | the `tsum` is junk where it diverges; for `a ≥ 0`, divergence near `0⁺` contradicts `h` itself |
| `KoukoulopoulosMaynard` | `koukoulopoulos_maynard` | junk, benign | `p / q` at `q = 0`: coprimality forces `(1, 0)`, and `|x| < f 0 / 0 = 0` keeps it out of the set; the `n = 0` summand is one term |
| `LukacsProportionSumIndependenceTheorem` | `lukacs_proportion_sum_independence_iff` | junk, benign (excluding) | `X / (X + Y)` is junk on the null set `X + Y = 0`; independence ignores null sets |
| `NagellLutzTheorem` | `NagellLutz1`, `NagellLutz2` | self-guarding | `addOrderOf P` is guarded by `hx : 0 < addOrderOf P`, Mathlib's idiom for finite order |
| `StarOfDavid` | `starofdavid` | junk, benign | `n - 1`, `k - 1` truncate at `0`; the identity still holds there (`decide` for `n, k < 12`) |
| `SzemerediTheorem` | `szemeredi` | junk, benign | the density at `n = 0` (through the well-definedness of the boundedness conditions of `upperDensity`'s `limsup`) |

Definitions:

| Problem | Definition | Bucket | What |
|---|---|---|---|
| `BrascampLieb` | `LinearMap.EssRankAux`, `LinearMap.EssentialRank` | order | the type of `hn : Module.finrank 𝕜 E = n` needs `Module.rank 𝕜 E < ℵ₀`, but upstream's `variable` line binds `[FiniteDimensional 𝕜 E]` after `hn` |
| `FareySequence` | `FareySet` | junk, benign | `n / d` at `d = 0`; `0` is in the set anyway |

Junk that does not depend on the statement is reported once, at the definition: `FareySet` fails
itself, and `farey_riemann_abs` still fails through `FareyDifference`. The definition
`SzemerediTheorem.upperDensity` is certified: its junk `… / n` at `n = 0` is inside the `limsup`,
which only needs its function eventually (see the last section), and `szemeredi` still fails
through the boundedness conditions. `BrascampLieb`'s statement `upperBound` is certified.

## Refactoring the failing statements

A failing statement `X` is rewritten so that nothing in it can take a junk value, the rewrite
`X.refactored` is certified by `attribute [well_defined …] X.refactored`, and Lean proves
`X.iff_refactored : type_of% X ↔ type_of% X.refactored`. The original statement, its triage
comment and its failing check stay as they are; a `-- refactored:` line points to the rewrite.

**9 of the 13 failing statements are refactored, all 9 rewrites are certified, and all 9
equivalences are proved without `sorry`.** The other 4 would need an explicit default value
(`if … then 0 else …`) and are not refactored.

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

Not refactored (the junk would have to become an explicit default value):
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
| `SinkhornTheorem` | certificate of the helper `RCseq`: by induction the scalings stay positive, so the row and column sums inverted in each step are positive |

No `-- UNRESOLVED:`.

## Hand proofs

The discharger misses true obligations in many problems; they are proved in
`attribute [well_defined by …]`. Typical ones: finiteness for `ncard`/`Nat.card` (Aztec diamond
tilings, points of an elliptic curve over a finite field, sum-free subsets, generalized
progressions in `Freiman`), integrability for `∫` (translates in `Anderson`, truncations in
Kolmogorov's three-series theorem), summability for `tsum` (`LeCam`, `JacobiFourSquare`), and
arithmetic guards that need a lemma (`log (log n) > 0` for `n ≥ 3`, `2 ∣ n - 1` for Proth numbers,
`b ^ n ≤ a ^ n` in Zsigmondy). Two needed real theorems: `Linnik` (the least prime in an
arithmetic progression exists: Dirichlet's theorem, `Nat.forall_exists_prime_gt_and_eq_mod`) and
`PseudoArithmeticPeriod` (the order of `2` modulo `2n + 1` exists: Euler's theorem).

Definitions whose body needs a proof have it in their own `@[well_defined … by …]`:
`PMF.apply_NNReal` (`CondorcetJury`), `Nat.oddPart` (`NonSquareFreeWeird`), `pol_num`
(`PolygonalNumberTheorem`), `A002326` (`PseudoArithmeticPeriod`, Euler's theorem), `MatrixRank`
(`RoucheCapelli`). `IrrationalityMeasure` (`RothTheorem`) needs no proof (`sSup` in `ℝ≥0∞` is
total with the current tags). Five recursive definitions have explicit conditions and their own
certificate (`U`, `commFin`, `frankWolfeSeq`, `independentSum`, `RCseq`).

Closed conditions are proved at the definition: `IsProbabilityMeasure (gaussianReal 0 1)` for
`stdNormalCDF` (`ErdosKacTheorem`), `CompleteSpace ℝ` for `PL_dim1_conclusion`
(`PrekopaLeindler`). In `BrascampLieb` the parameters `hm : finrank W = m` of
`EssentialRankRestrict` and `Datum.AcuityWithin` need `Module.rank W < ℵ₀` (a submodule of a
finite-dimensional space), and `loc_reg_constant_g` the instances and the positive determinant of
`loc_constant_g_of` (`loc_c_PosDef`).

## Tags of the support layer

The 21 definitions of the vendored support layer `LiveLeanTriathlonSorry` are reviewed. One has a
real condition: `LinearMap.IsPosDef T := T.IsPositive ∧ T.det ≠ 0` uses `LinearMap.det`, which is
`1` without a finite basis, so in infinite dimensions `IsPosDef` is just `IsPositive` (condition
`T.IsPositive → FiniteDimensional 𝕜 E`). Its uses in LeanTriathlon (`BrascampLieb`) are all
finite-dimensional.

## Findings about the checker and the tags

1. **Parameter types are checked left to right, instances included** (`BrascampLieb`): a hypothesis
   `hn : finrank 𝕜 E = n` bound before `[FiniteDimensional 𝕜 E]` is an `order` failure.
2. **Closed conditions must be proved at the definition**: instances (`CompleteSpace ℝ`,
   `IsProbabilityMeasure (gaussianReal 0 1)`) are obligations of the definition, and false ones
   (`∀ n, (n : ℝ) ≠ 0`, `d ≠ 0` for every `d ≤ k`) make it fail.
3. **`well_defined%` repeats the conditions' own well-definedness**: the expanded condition of
   `loc_reg_constant_g` contains the same `FiniteDimensional`/`Free`/`Finite` conditions several
   times, and `worpitzky` has an obligation `P → P` (`P` a `∀`-statement about `Perm (Fin n)`)
   that `grind` does not close.
4. **`wd_split` splits `<` on `Cardinal`** (`apply And.intro` unfolds `a < b` to
   `a ≤ b ∧ ¬b ≤ a`), and `wd_conds`/`intros` introduce `≠`; `BrascampLieb` therefore closes
   leaves before splitting (`repeat' first | leaf | refine ⟨?_, ?_⟩ | intro _`). Proofs of
   problems whose goals come as several goals instead of one conjunction (`Worpitzky`,
   `ZsigmondyTheorem`, `PrekopaLeindler`, `LinnikTheorem`, `BrascampLieb`) are written for that
   shape.
5. **Missing tag: the matrix inverse.** `A⁻¹` on matrices (`0` for singular `A`) is tagged
   `IsUnit A.det` (`Mathlib.LinearAlgebra.Matrix.NonsingularInverse`). `BauerFike` uses it under
   `hV : IsUnit V.det`.
6. **Overtagging of complete lattices and `ℕ`.** `sSup`/`iSup` in `ℝ≥0∞` (a complete lattice)
   would demand `Nonempty` and `BddAbove`, and `sInf` on `ℕ` would demand `BddBelow`; all trivial
   or wrong for these carriers (`sSup ∅ = ⊥` is meaningful). They are provable here (`Roth`,
   `BrascampLieb`, `Linnik`, `PseudoArithmeticPeriod`).
7. **Self-guarding again** (`NagellLutz`, `HardyLittlewood`), as in miniF2F: allowing a hypothesis
   to assume itself would accept both.
8. **Named tactics** (`wd_arith`, `wd_lt_tactics` in `WellDefinedBenchmark.lean`, called
   explicitly in `by`; `wd_discharger` itself stays `grind` after unfolding): instances, sums over
   and subsets of finite types, `0 ≤ normSq z`, `0 < log n`, finite ranks.
9. **An argument whose type matches the parameter only up to unfolding** must still get its
   obligation. In `BrascampLieb`, the `NNReal` division in `loc_constant_g_of` divides by
   `⟨LinearMap.det …, _⟩ : {r : ℝ // 0 ≤ r}`, and `NNReal` is that subtype only after unfolding;
   its `≠ 0` condition holds (the operator is positive definite, `loc_c_PosDef`) and is proved in
   the file.
10. **Sorries and `UNRESOLVED`**: only the helper `RCseq` of `SinkhornTheorem` is closed with a
    `sorry`.

## Tagging the asymptotic notations and `limsup`

`Asymptotics.IsBigO`, `IsLittleO`, `IsTheta`, `IsBigOWith` and `IsEquivalent` (`=O[`, `=o[`,
`=Θ[`, `~[`, and the `≪`/`≫` of formal-conjectures) are tagged with `∀ᶠ x in l, DefinedAt f x` for
both functions, `Filter.IsBoundedUnder`/`IsCoboundedUnder` likewise, and `limsup`/`liminf` (and
`blimsup`/`bliminf`) get the condition `∀ᶠ x in f, DefinedAt u x` before their boundedness
conditions. The checks use `wd_eventually` (and `wd_pointwise` before hand proofs). This certifies
the definition `SzemerediTheorem.upperDensity` (`|A ∩ [0, n]| / n` at `n = 0` is one term of a
`limsup`); `szemeredi` still fails on the boundedness conditions.
