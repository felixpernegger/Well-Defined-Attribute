# Ben Green's open problems in the new design: results

The 55 files of `old/benchmark/FormalConjectures/GreensOpenProblems/`, ported to the new design
(`new/benchmark/README.md`): 218 statement checks, and every local definition checked against its
explicit conditions where it is declared. `status.tsv` is the last run, `triage.tsv` lists every
unsolved obligation.

**197 of the 218 statements are certified, 21 fail; 2 definitions fail their own check; every
failure is triaged.** Old: 156 certified, 62 failing. No statement is false, vacuous or weaker
than intended because of junk (as in old).

## Differences from the old design

| Check | old → new | Why |
|---|---|---|
| `Green35`: `green_35.lower`, `green_35.upper`, `c_2_lower`, `c_inf_lower`, `c_inf_upper`, `c_inf_upper_ae25`, `c_inf_upper_ggtw25`, `c_inf_lower_young` | fail → certified | The junk is in the constant `c` (`ConvolutionExistsAt f f a` at every point, benign under `eLpNorm`); new reports it once, at `c`. `green_35.lower` and `c_2_lower` also needed `0 ≤ √(4/7)` (`positivity`), which old never reached. |
| `Green35.c` (definition) | – → `junk, benign` | the same junk, now at the definition |
| `Green24`: `upper_HL`, `lower_HL`, `conjecture` | fail → certified | The junk `/ n ^ 2` at `n = 0` inside the `limsup` of the constant `gamma` is reported at `gamma`. |
| `Green24.gamma` (definition) | – → `junk, benign` → certified (below) | the same junk; its `IsBoundedUnder`/`IsCoboundedUnder` obligations are proved (new lemmas `ratio_isBoundedUnder`, `ratio_isCoboundedUnder`) |
| `Erdos507.α` (77, definition) | – → `junk, benign` | A condition independent of the arguments (`minTriangleArea S` for every `S`) is checked at `α` itself; `green_77` still fails as in old. |

Every other verdict is the old one, with the old triage comment; where obligations are now
explicit conditions instead of `X.WellDefinedAt`, the old reasons still apply.

## Summary

| Outcome | Statements |
|---|---|
| certified | 197 |
| …of which through a `sorry` (old reasons: van der Waerden, Rado, [FSS20], [GrSa25], [Ma15], CRT, trigonometric zeros, support functions of `Φ`) | as in old |
| `junk, benign` | 20 |
| `junk, benign (excluding)` (21, `k = 0`) | 1 |
| **failing** | **21** |
| failing definitions (`c`, `α`), all `junk, benign` | 2 |

The definitions old certified with a hand-proved `well_defined_iff` are certified by the same
proofs in their `@[well_defined … by …]` (14 `W`, 16 `f`, `g`, 19 `C`, 22 `N₀`, 24
`max013AffineTranslates`, 32 `HasLargeGapDilate`, `HasCosetHole`, 37 `m`, 38
`LargestAdmissibleCardinality`, `C₂`, 39 `proportionCoverable`, 40 `minDensity`,
`minDensityFinset`, 42 `CohnElkiesAdmissible`, `CohnElkiesOptimal`, 46 `maxY`, 51
`guaranteedMaxCosetDim`, 72 `AllowedSetSize`); `maxY`'s sorry is narrower now (nonemptiness is
proved, only `BddAbove` is sorried).

## Findings about the port and the new design

1. **Junk in constants and in argument-independent conditions is reported at the definition**,
   once, instead of at each statement using it (24, 35, 77).
2. **`72 AllowedSetSize`**: the new condition `1 ≤ k` is checked to cover the body, but that it
   is also necessary (`k = 0` gives `sSup ∅`) is no longer machine-checked (old proved the
   equivalence); the comment states it.
3. **Proof shapes**: conditions of `sInf`/`sSup` come as separate goals (41, 21); a definition's
   `by` block also runs on the obligations of its conditions, where `h_wd` is not yet available,
   and a failing `first | …` there is a tactic error rather than a `could not prove`
   (`all_goals try first | …` keeps the failure visible).
4. **Generated conditions**: dummy binders and trivial conditions from the dump cause
   unused-variable warnings; `wd_conds` does not split a conjunctive condition
   (`well_defined% (baseΦ G)`), nor instantiate a `∀` whose variable is unused.

## Tagging `Filter.Eventually` (2026-10-28)

`Filter.Eventually p f` is tagged `if [∀ᶠ x in f, DefinedAt p x]`, so the obligations of a
`∀ᶠ x in atTop, P x` concern large `x` only. The checks use `wd_eventually` and, before hand
proofs written for the pointwise obligations, `wd_pointwise`. Certified by this (all `junk, benign`
before, junk at small arguments under `∀ᶠ`): `zhao_question` (16), `green_2`,
`green_2_lower_bound_sanders`, `green_2_upper_bound_choi`, `green_2_upper_bound_ruzsa`,
`green_32.variants.dirichlet_regime`, `green_51.one_half`, `green_66`,
`green_66.variants.trivial_bound`.

## Tagging the asymptotic notations and `limsup` (2026-10-28)

`Asymptotics.IsBigO`, `IsLittleO`, `IsTheta`, `IsBigOWith` and `IsEquivalent` (`=O[`, `=o[`,
`=Θ[`, `~[`, and the `≪`/`≫` of formal-conjectures) are tagged with `∀ᶠ x in l, DefinedAt f x` for
both functions, `Filter.IsBoundedUnder`/`IsCoboundedUnder` likewise, and `limsup`/`liminf` (and
`blimsup`/`bliminf`) get the condition `∀ᶠ x in f, DefinedAt u x` before their boundedness
conditions. The checks use `wd_eventually` (and `wd_pointwise` before hand proofs). Certified by this (all
`junk, benign` before, junk at small arguments): 9 `green_9_i`, `green_9_ii`; 14
`green_14_lower_bound_brown_landman_robertson`, `_green`, `_hunter`, `_li_shu`,
`green_14_upper_bound_kelley_meka`, `_schoen`; 16 `green_16_upper_bound`; 25 `green_25.lower`,
`.upper`, `.variants.lower_ess89`, `.upper_ess89`, `.upper_ess89_trivial`; 26
`green_26.variants.alm91`; 32 `green_32.variants.log_regime`; 46 `green_46.improve_lower`,
`.improve_upper_conjectured`, `.variants.lower`; and the definition 24 `gamma` (the `limsup`).

## Tagging `∃ᶠ`, `=ᶠ`, `≤ᶠ`, `limUnder` and `Summable` (2026-10-28)

`Filter.Frequently`, `EventuallyEq`, `EventuallyLE` and `limUnder` need their functions only
eventually, and `Summable f` only cofinitely (questionable, see `new/Questionable/Mathlib.md`);
`tsum f` still needs `f` everywhere. Certified by this:
`green_36` and `green_36.variants.cks05` (`junk, benign` before: `n ^ (2 - ε)` at `n = 0`, invisible
to `∃ᶠ n in atTop`).
