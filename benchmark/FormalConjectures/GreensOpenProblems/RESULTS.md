# Ben Green's open problems: results

The 55 files of `benchmark/FormalConjectures/GreensOpenProblems/` (source, setup and markers:
`benchmark/README.md`; formal-conjectures commit `12eb5ac3`): 218 statement checks, and every local
definition checked against its explicit conditions where it is declared. Problems 63 and 81 only
point to Erdős 424 and 510 (`ErdosProblems/`) and are left out. The statements are the declarations
tagged `category research …` or `textbook`. `status.tsv` is the last run
(`python3 scripts/benchmark.py run green`), `triage.tsv` lists every unsolved obligation.

**197 of the 218 statements are certified, 21 fail; 2 definitions fail their own check; every
failure is triaged.** No statement is false, vacuous or weaker than intended because of junk. All
failures are benign (`junk, benign`).

## Summary

| Outcome | Statements |
|---|---|
| certified | 197 |
| ...of which through a `sorry` (13 `sorry`s, reasons below) | 57 |
| `junk, benign` | 20 |
| `junk, benign (excluding)` (21, `k = 0`) | 1 |
| **failing** | **21** |
| failing definitions (`c`, `α`), both `junk, benign` | 2 |

The failing statements are in 12, 14, 21, 27 (7), 44 (2), 47, 51 (3), 64, 72, 77, 82 and 85.

Definitions with an explicit condition, or with `if []` (always defined), whose proof is in their
`@[well_defined … by …]`: 14 `W` (through the van der Waerden sorry), 16 `f`, `g`, 19 `C`, 22
`N₀`, 24 `max013AffineTranslates`, 32 `HasLargeGapDilate`, `HasCosetHole`, 37 `m`, 38
`LargestAdmissibleCardinality`, `C₂`, 39 `proportionCoverable`, 40 `minDensity`, `minDensityFinset`,
42 `CohnElkiesAdmissible`, `CohnElkiesOptimal`, 46 `maxY`, 51 `guaranteedMaxCosetDim` (`if α ≤ 1`),
72 `AllowedSetSize` (`if 1 ≤ k`). The definition's check certifies every statement using it: 40
checks of 14 rest on `W`'s. `maxY`'s sorry is narrow (nonemptiness is proved, only `BddAbove` is
sorried).

## Notes on the checks

- **Junk in constants and in argument-independent conditions is reported once, at the definition**,
  not at each statement using it. `Green35.c` needs `ConvolutionExistsAt f f a` at every point
  (`junk, benign`: it fails only on a null set, which `eLpNorm` ignores), so the eight statements of
  35 (`green_35.lower`, `.upper`, `c_2_lower`, `c_inf_lower`, `c_inf_upper`, `c_inf_upper_ae25`,
  `c_inf_upper_ggtw25`, `c_inf_lower_young`) are certified; `green_35.lower` and `c_2_lower` also
  need `0 ≤ √(4/7)` (`positivity`). `Green24.gamma` has the junk `/ n ^ 2` at `n = 0` inside a
  `limsup`; it is reported at `gamma` (`junk, benign`) and `upper_HL`, `lower_HL`, `conjecture` are
  certified. `gamma`'s `IsBoundedUnder`/`IsCoboundedUnder` obligations are proved (lemmas
  `ratio_isBoundedUnder`, `ratio_isCoboundedUnder`), so the definition is certified.
  `Erdos507.α` (77) needs `minTriangleArea S` for every `S`, which is independent of the arguments,
  so `α` fails itself (`junk, benign`); `green_77` fails too.
- **`72 AllowedSetSize`**: the condition `1 ≤ k` is checked to cover the body. That it is also
  necessary (`k = 0` gives `sSup ∅`) is not machine-checked; the comment states it.
- **Proof shapes**: conditions of `sInf`/`sSup` come as separate goals (41, 21). A definition's
  `by` block also runs on the obligations of its conditions, where `h_wd` is not yet available, and
  a failing `first | …` there is a tactic error rather than a `could not prove`
  (`all_goals try first | …` keeps the failure visible). `wd_conds` does not split a conjunctive
  condition (`well_defined% (baseΦ G)`), nor instantiate a `∀` whose variable is unused. Dummy
  binders and trivial conditions of a definition cause unused-variable warnings.
- **Mathlib v4.35.0-rc2 cannot synthesize `Module (ZMod 2) (Fin n → ZMod 2)`** (plain
  `import Mathlib`), so 51 to 53 need `set_option backward.isDefEq.respectTransparency false`
  (`-- ported:`), and 50 uses it locally for `Module.rank_lt_aleph0`.
- **`grind` misses easy positivity** (`0 ≤ 2 ^ n`, `0 ≤ √x`, `√↑↑q ≠ 0`, `0 ≤ C * p ^ (1 - θ)`);
  `positivity` closes them (31, 32, 33, 39, 42).
- **`sInf` on `ℕ` always asks for `BddBelow`**, closed by `OrderBot.bddBelow _`; noise only.
- **Soundness of argument types**: in 57, `supportFn (ZMod 3) ![-1, -3, 3] S` (`![…] : Fin 3 → ℂ`
  at a parameter of type `ZMod 3 → ℂ`) has a type that matches the parameter only up to unfolding.
  Matching a pattern checks the types of assigned pattern variables at default transparency, so the
  obligation appears and holds (regression in `WellDefinedTest/Statement/Regressions.lean`).
- **A dependent type gives one obligation per occurrence**: `Σ r, Icc 1 (2 r ^ 2 - 1) → Fin 2`
  yields 28 near-identical obligations for one statement (14).

## Typical failures

- **Asymptotic contexts** (`atTop`, `=O`, `=o`, `≪`, `~[atTop]`, `∀ᶠ`, `∃ᶠ`, `limsup`): the
  remaining ones are `log n`, `log (log n)` at small `n` inside `∀ᶠ n in atTop` (82), `log N` at
  `N = 0` (51), `(log (1 / α))⁻¹` at `α = 1` (85, a degenerate parameter). The tags of the
  asymptotic notations, `Filter.Eventually` and `limsup` (sections below) certify the others.
- **`sInf ∅ = 0` / `sSup ∅ = 0` where no witness exists**: `m p` at `p = 0, 1, 2` (27, 7 checks,
  under `primesAtTop`, which ignores finitely many primes), `guaranteedMaxCosetDim n α` for `α > 1`
  (51), `α n` for `n ≤ 2` (77), `minColours` at `k = 0` (21, the `excluding` case: the intended value
  is `∞`, and the problem tacitly has `k ≥ 1`), `AllowedSetSize 0 N` (72, the bound reads `0 ≤ 0`).
- **Intended truncation**: `p i / 2` and `(p + 1) / 2` in `ℕ` where the docstring asks for the
  floor (44, 47); `i + 1`, `i + 2` in `Fin 5`, "indices modulo 5" (12); `Ω (p - 2)` only at `p = 2`
  (64); the type `Icc 1 (2 r ^ 2 - 1)`, empty at `r = 0` as intended (14).
- **Function arguments must be defined everywhere** (77): `minTriangleArea S` for every `S`,
  although the image only uses non-collinear `S` (as Brennan and `IsPolyTime` in Wikipedia).
- **The convolution tag** (`ConvolutionExistsAt` at every point) is stricter than uses under an
  integral or `eLpNorm` need (35): `f x ∝ |x - 1/2| ^ (-1/2)` diverges at `a = 1`.

## Sorries

13 `-- sorry:` lemmas, which 57 statements rely on: the finite van der Waerden theorem for `W k r`
(14, 40 checks; Mathlib only has the infinite form, `Combinatorics.exists_mono_homothetic_copy`),
Rado's theorem (21), nonemptiness of the exponent set by [FSS20] (19) and of `N₀ r` by [GrSa25]
(22), the upstream-sorried `minCopies_set_nonempty` [Ma15] (41, four uses), boundedness of `maxY x`
by the Chinese remainder theorem (46), finiteness of the zero set of a nonzero trigonometric
polynomial (82), boundedness of the support functions of `Φ` and `Φ'` (57). Each has its reason
next to it.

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
eventually, and `Summable f` only cofinitely (questionable, see `Questionable/Mathlib.md`);
`tsum f` still needs `f` everywhere. Certified by this:
`green_36` and `green_36.variants.cks05` (`junk, benign` before: `n ^ (2 - ε)` at `n = 0`, invisible
to `∃ᶠ n in atTop`).
