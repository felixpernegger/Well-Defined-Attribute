# Paper problems in the new design: results

The 32 files of `old/benchmark/FormalConjectures/Paper/`, ported to the new design
(`new/benchmark/README.md`): 130 statement checks (the 127 main statements of old less
`DegreeSequencesTriangleFree.F`, which is a definition now, plus the 4 recursive local definitions
`CatchUpConjecture.valueAux`, `MonochromaticQuantumGraph.vertices`, `pmSumListAux`,
`ZagierMZV.zagierDim`, certified on their own as in old), and 74 local definitions checked against
their explicit conditions where they are declared. `status.tsv` is the last run.

**117 of the 130 statements are certified (2 through a `sorry`), 13 fail; 1 definition fails its
own check; every failure is triaged.** Old: 116 of 131 certified, 15 failing. No statement is
false, vacuous or weaker than intended because of junk (as in old).

## Differences from the old design

| Check | old → new | Why |
|---|---|---|
| `ZagierMZV`: `zagier_conjecture`, `zagier_upper_bound` | fail (`junk, benign`) → certified (hand proof) | The junk (`multiZeta` is a function argument of the image, divergent for non-admissible indices) is in `mzvSetOfWeight` and is reported there. The remaining obligation, `Module.rank ℚ (mzvSpanOfWeight n) < ℵ₀`, is proved by the new lemmas `finite_admissible_weight` (finitely many admissible indices of weight `n`) and `rank_mzvSpanOfWeight_lt`. |
| `ZagierMZV.mzvSetOfWeight` (definition) | – → `junk, benign` | the same junk, now at the definition |
| `DegreeSequencesTriangleFree.F` | statement check → definition check (passes) | `F` carries `@[well_defined if [Nonempty, BddBelow] …]` and is checked where declared; its uses `F_three`, `F_four_le` keep their `sorry`s (now one goal per condition: `BddBelow` by `OrderBot.bddBelow`, nonemptiness sorried as in old) |

Every other verdict is the old one, with the old triage comment.

## Summary

| Outcome | Statements |
|---|---|
| certified by `wd_discharger` alone | 99 |
| certified with a hand proof in `attribute [well_defined by …]` (5 of them using `wd_split` / `wd_erdos`: `CasasAlvero` ×4, `ReedOmegaDeltaChi`) | 16 |
| certified with a `sorry` (`F 3`, `F 4`: the paper's examples exist) | 2 |
| **certified** | **117** |
| `junk, benign` | 12 |
| `junk, self-refuting` (`WeakTiling.problem_4_3`) | 1 |
| **failing statements** | **13** |
| failing definitions (`mzvSetOfWeight`, `junk, benign`) | 1 |

The old hand-proved `well_defined_iff … if []` of local definitions are now the `by` blocks of
their `@[well_defined …]` (so the statements using them, old's "certified through a
`well_defined_iff`", now count as certified by the discharger alone): `DeGiorgi_conclusion`, `HasDistinctConjClassSizes`,
`IsWeakTilingMeasure`, `IsTwinPrime`, `Rupert.SO3`. Newly needed `by` blocks (obligations old
closed without a proof, or that are now checked at the definition): `NLSCritical.energy` and
`L10_local` (`CompleteSpace ℝ` of the Bochner integral, `0 ≤ Complex.normSq`),
`VoronovskajaTypeFormula.bezierBias` (`IsProbabilityMeasure (gaussianReal 0 1)`,
`0 ≤ cdf … t ≤ 1`).

## Port edits (`-- port:`)

- `NLSCritical.energy`, `L10_local`: the dumped conditions `0 ≤ Complex.normSq (u x)` (of `‖u x‖`)
  are proved in the `by` block instead of assumed.
- `WeakTiling.HasBoundedDensity`: the trivial dumped condition `Finite → Finite` is dropped.
- `ZagierMZV`: helper lemmas `finite_admissible_weight`, `rank_mzvSpanOfWeight_lt`.
- `DegreeSequencesTriangleFree`: `F_three`, `F_four_le` proofs reshaped for the separate goals.

## Findings

1. **Instance conditions are obligations**: `CompleteSpace ℝ` (integral tag) and
   `IsProbabilityMeasure` are not closed by `grind`; `infer_instance` in the `by` block does.
2. **A statement also checks the well-definedness of the instantiated conditions** of the
   definitions it uses (e.g. `NLS_apriori` gets `CompleteSpace ℝ` and `0 ≤ normSq` from the
   integrals inside `L10_local`'s conditions).
3. **Junk bound inside a definition** (an image, a set) fails the definition itself
   (`mzvSetOfWeight`), as for constants.
