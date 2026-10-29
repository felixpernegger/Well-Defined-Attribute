# LeanTriathlon in the new design: results

All 111 problems of LeanTriathlon (`LiveLeanTriathlonSorry/<Name>/All.lean`, commit `2aede42`), one
file each, ported from `Archive/benchmark/LeanTriathlon/` (see `benchmark/README.md`) and checked
with the attribute of the new design against the tags of `WellDefinedMathlib`. Markers as in
`Archive/benchmark/README.md`, plus `-- port:`; `status.tsv` is the last run
(`python3 scripts/benchmark.py run leantriathlon --new`).

**The statements have the same verdicts as in the old design**: of the 112 main statements
(111 problems, `NagellLutzTheorem` has two), **99 are certified and 13 fail**, the same 13 as in
old, each with its old triage comment; the 9 refactorings `X.refactored` are certified again and
their equivalences `X.iff_refactored` still compile. What is new is that **definitions are checked
where they are defined**: 3 of the 101 definition checks fail (2 `order`, 1 `junk, benign`), all
triaged. So 16 checks fail in total (old: 13), and one problem, `BrascampLieb`, fails although its
statement is certified. No statement is made false or vacuous by a junk value.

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

Statements (unchanged from old, see `Archive/benchmark/LeanTriathlon/RESULTS.md` for the details):

| Problem | Statement | Bucket | What |
|---|---|---|---|
| `BauerFike` | `bauer_fike` | junk, benign | `⨆ i : Fin n, ‖D i i‖` at `n = 0`; vacuous there |
| `CriticalLineTheorem` | `critical_line` | order | `riemannZeta s = 0 ∧ s.re = 1 / 2`: the guard comes second |
| `ErdosKacTheorem` | `erdos_kac` | junk, benign | `normalizedOmega n` for `n ≤ 2`, `card / N` at `N = 0` |
| `FareySequence` | `farey_riemann_abs` | junk, benign | `FareyDifference` divides by `FareyCard 0 - 1 = 0`; irrelevant for `=O[atTop]` |
| `FreimanTheorem` | `Freiman` | junk, benign | `QuotSum ∅ = 0 / 0` |
| `GaussLucas` | `Complex.mem_convexHull_roots_of_mem_derivative_roots` | junk, benign (excluding) | `roots 0 = ∅` |
| `HardyLittlewoodTauberian` | `tauberian` | self-guarding | the `tsum` where it diverges |
| `KoukoulopoulosMaynard` | `koukoulopoulos_maynard` | junk, benign | `p / q` at `q = 0`, the `n = 0` summand |
| `LukacsProportionSumIndependenceTheorem` | `lukacs_proportion_sum_independence_iff` | junk, benign (excluding) | `X / (X + Y)` on a null set |
| `NagellLutzTheorem` | `NagellLutz1`, `NagellLutz2` | self-guarding | `0 < addOrderOf P` |
| `StarOfDavid` | `starofdavid` | junk, benign | `n - 1`, `k - 1` truncate |
| `SzemerediTheorem` | `szemeredi` | junk, benign | the density at `n = 0` (now through the well-definedness of `upperDensity`'s boundedness conditions) |

Definitions (new):

| Problem | Definition | Bucket | What |
|---|---|---|---|
| `BrascampLieb` | `LinearMap.EssRankAux`, `LinearMap.EssentialRank` | order | the type of `hn : Module.finrank 𝕜 E = n` needs `Module.rank 𝕜 E < ℵ₀`, but upstream's `variable` line binds `[FiniteDimensional 𝕜 E]` after `hn` |
| `FareySequence` | `FareySet` | junk, benign | `n / d` at `d = 0`; `0` is in the set anyway |

## Refactoring the failing statements

As in old: **9 of the 13 failing statements are refactored, all 9 rewrites are certified, and all
9 equivalences compile** (`critical_line`, GaussLucas, `NagellLutz1/2`, `koukoulopoulos_maynard`,
`Freiman`, `bauer_fike`, `starofdavid`, `tauberian`). Not refactored (postponed, explicit default
values): `lukacs_proportion_sum_independence_iff`, `erdos_kac`, `farey_riemann_abs`, `szemeredi`.
The rewrites, their proofs and the equivalence proofs are those of old (see the old `RESULTS.md`);
only `prove_well_defined X.refactored [by …]` became `attribute [well_defined [by …]] X.refactored`.

## Sorries

| Problem | Obligation (evidently true) |
|---|---|
| `SinkhornTheorem` | certificate of the helper `RCseq` (as in old): by induction the scalings stay positive, so the row and column sums inverted in each step are positive |

No `-- UNRESOLVED:`.

## Hand proofs

The hand proofs of old carry over, without `wd_unfold`. In the new design the conditions of a
definition are explicit, so a definition whose body needed a proof in old (via
`well_defined_iff … if [] := proof`) now gets that proof in its own `@[well_defined … by …]`:
`PMF.apply_NNReal` (`CondorcetJury`), `Nat.oddPart` (`NonSquareFreeWeird`), `pol_num`
(`PolygonalNumberTheorem`), `A002326` (`PseudoArithmeticPeriod`, Euler's theorem), `MatrixRank`
(`RoucheCapelli`). `IrrationalityMeasure` (`RothTheorem`) needs no proof any more (`sSup` in `ℝ≥0∞`
is total with the current tags). Closed conditions that the dump dropped are proved at the
definition: `IsProbabilityMeasure (gaussianReal 0 1)` for `stdNormalCDF` (`ErdosKacTheorem`; old
left `stdNormalCDF.WellDefinedAt` unproved at the failing `erdos_kac`), `CompleteSpace ℝ` for
`PL_dim1_conclusion` (`PrekopaLeindler`). In `BrascampLieb` the parameters `hm : finrank W = m` of
`EssentialRankRestrict` and `Datum.AcuityWithin` need `Module.rank W < ℵ₀` (a submodule of a
finite-dimensional space), and `loc_reg_constant_g` the instances and the positive determinant of
`loc_constant_g_of` (`loc_c_PosDef`).

## Differences from the old design

No statement verdict differs. Differences in the checks:

| Check | Old | New | Reason |
|---|---|---|---|
| `BrascampLieb`: `EssRankAux`, `EssentialRank` | not checked (`for body` checked only the body; the uses were finite-dimensional) | fail, `order` | the new design checks a definition's parameter types left to right, and `[FiniteDimensional 𝕜 E]` comes after `hn` in upstream's `variable` line. The problem `BrascampLieb` thus fails (old: certified); its statement `upperBound` is certified |
| `FareySequence`: `FareySet` | junk reported at `farey_riemann_abs` | fail, `junk, benign` | junk independent of the statement is reported once at the definition; `farey_riemann_abs` still fails (`FareyDifference`) |
| `SzemerediTheorem`: `upperDensity` | junk reported at `szemeredi` | certified (since the `limsup` tag, see the end) | the junk `… / n` at `n = 0` is inside the `limsup`, which now only needs its function eventually; `szemeredi` still fails, through the boundedness conditions |

Hence 16 failing checks instead of 13, and 98 certified problems instead of 99. Edits beyond the
generated port (all marked `-- port:`):

- `Kraft`: the dumped condition `WellDefinedDump.wdOf (stringsOfLength n)` (a dump artefact)
  replaced by no condition (`stringsOfLength` has none).
- `SchanuelLemma`: the main statement `Schanuel1` is a `def` tagged `@[well_defined]`, which
  already checks it; the generated `attribute [well_defined] Schanuel1` (from old's
  `prove_well_defined`) failed with "a declaration with this name already exists" and is removed.
- `BrascampLieb`: the conditions of `loc_constant_g_of` and `loc_reg_constant_g` contained elided
  proofs `⋯` from the dump; written out (`(loc_c_PosDef D A hA).det_pos.le`,
  `fun j ↦ (A.prop j).1`).
- `PrekopaLeindler`, `ErdosKacTheorem`: proofs of dropped closed (instance) conditions.
- Proofs whose goals changed shape (several goals instead of one conjunction): `Worpitzky`,
  `ZsigmondyTheorem`, `PrekopaLeindler`, `LinnikTheorem`, `BrascampLieb`.

## Findings about the checker, the port and the tags

1. **Parameter types are checked left to right, instances included** (`BrascampLieb`): a hypothesis
   `hn : finrank 𝕜 E = n` bound before `[FiniteDimensional 𝕜 E]` is an `order` failure. Old's
   `for body` did not check parameter types of definitions.
2. **The dump drops closed conditions**, so the generated definitions lack them: instances
   (`CompleteSpace ℝ`, `IsProbabilityMeasure (gaussianReal 0 1)`) must be proved at the
   definition, and false ones (`∀ n, (n : ℝ) ≠ 0`, `d ≠ 0` for every `d ≤ k`) make it fail.
3. **The dump prints elided proofs (`⋯`) and `WellDefinedDump.wdOf`**, which do not elaborate.
4. **The port emits a second check for main statements that are `def`s** (`SchanuelLemma`).
5. **`well_defined%` repeats the conditions' own well-definedness**: the expanded condition of
   `loc_reg_constant_g` contains the same `FiniteDimensional`/`Free`/`Finite` conditions several
   times, and `worpitzky` got an obligation `P → P` (`P` a `∀`-statement about `Perm (Fin n)`)
   that `grind` did not close.
6. **`wd_split` splits `<` on `Cardinal`** (`apply And.intro` unfolds `a < b` to
   `a ≤ b ∧ ¬b ≤ a`), and `wd_conds`/`intros` introduce `≠`; `BrascampLieb` therefore closes
   leaves before splitting (`repeat' first | leaf | refine ⟨?_, ?_⟩ | intro _`).
7. **Context pruning** was switched off for `upperBound` (and `BergeTheorem`), as in old;
   switching it off for `EssRankAux` made `grind` run for minutes without finishing. Since
   2026-10-29 there is no pruning; the full run kept every verdict (`PrekopaLeindler`'s proof
   covers the obligations that no longer coincide).

## Tagging the asymptotic notations and `limsup` (2026-10-28)

`Asymptotics.IsBigO`, `IsLittleO`, `IsTheta`, `IsBigOWith` and `IsEquivalent` (`=O[`, `=o[`,
`=Θ[`, `~[`, and the `≪`/`≫` of formal-conjectures) are tagged with `∀ᶠ x in l, DefinedAt f x` for
both functions, `Filter.IsBoundedUnder`/`IsCoboundedUnder` likewise, and `limsup`/`liminf` (and
`blimsup`/`bliminf`) get the condition `∀ᶠ x in f, DefinedAt u x` before their boundedness
conditions. The checks use `wd_eventually` (and `wd_pointwise` before hand proofs). Certified by this: the
definition `SzemerediTheorem.upperDensity` (`junk, benign` before: `|A ∩ [0, n]| / n` at `n = 0`,
one term of a `limsup`); `szemeredi` still fails on the boundedness conditions.
