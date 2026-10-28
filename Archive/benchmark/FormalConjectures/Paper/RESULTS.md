# Paper problems (formal-conjectures): results

The 32 files of `FormalConjectures/Paper` (formal-conjectures commit `12eb5ac3`), one benchmark
file each, checked with `prove_well_defined` against the tags of `WellDefinedOldMathlib`. The main
statements are the declarations tagged `category research …` or `textbook`, 127 of them, plus 4
recursive local definitions certified on their own (`CatchUpConjecture.valueAux`,
`MonochromaticQuantumGraph.vertices` and `pmSumListAux`, `ZagierMZV.zagierDim`): 131 checks.
`wd_discharger` is plain (`wd_unfold`, `grind`); what it misses is proved per statement in
`prove_well_defined X by …`, or once per local definition in a `well_defined_iff … if [] := …`
below it. See `Archive/benchmark/README.md` for the setup; `status.tsv` is the last run.

**116 of the 131 checks succeed** (2 of them with a `sorry` for an evidently true side
condition), **15 fail**, and **every failure is triaged** (a comment above its check).

**No statement is false, vacuous or weaker than intended because of junk.** 14 failures are
benign, one is self-refuting.

## Summary

| Outcome | Checks |
|---|---|
| certified by `wd_discharger` alone | 84 |
| certified with the named tactics of `Archive/WellDefinedOldBenchmark.lean` (`wd_erdos`) | 1 |
| certified with a hand proof, in `prove_well_defined … by` or in a `well_defined_iff` of a local definition | 29 |
| certified with a `sorry` (evidently true side condition, reason in the file) | 2 |
| **certified in total** | **116** |
| `junk, benign`: junk only at degenerate values, in limits, or coinciding with the intended value | 14 |
| `junk, self-refuting`: the junk value falsifies the hypothesis containing it | 1 |
| **failing in total** | **15** |

Local definitions with a hand-proved `well_defined_iff … if []` (always defined): `DeGiorgi_conclusion`
(10 checks: `n ≥ 1`, a bounded solution is `C²` hence line differentiable, subspaces of `ℝ^n` are
finite-dimensional), `HasDistinctConjClassSizes` (2: classes of a finite group are finite),
`IsWeakTilingMeasure` (2: `t ↦ 1_Ω (x - t)` is the indicator of a bounded set, of finite measure
for a locally finite `ν`), `IsTwinPrime` (`p - 2` only for primes), `Rupert.SO3` (`IsUnit (2 : ℝ)`).
Proofs in `prove_well_defined … by`: monic polynomials are nonzero (`CasasAlvero`, 4), the
Gourevitch series is summable (`centralBinom n ≤ 4 ^ n`, terms at most a cubic times `64⁻ⁿ`), the
clique number of a graph of maximum degree `6` is at most `7` (`ReedOmegaDeltaChi`), `univ` is a
connected dominating set of a connected graph (`SizeOrderConnectedDomination`), `2 ^ k - 1 ≠ 0`
and finiteness in `ZMod (2 ^ k - 1)` (`TuDengConjecture`), `2 ∣ N (N + 1)` (`CatchUpConjecture`),
`√3 ≤ 3` (`LatinSquare`), finiteness of edge sets of finite graphs (`RingelConjecture`), connected
graphs are nonempty (`DegreeSequencesTriangleFree`), positivity (`FusibleNumber`).

## Typical failures

- **Intended wrap-around in `Fin n`**: the Cayley table `i + j` of `ℤ_n` (`LatinSquare.z`, 3
  checks) and the cyclic shifts `f 0 v + i` in `Fin (2n + 1)` (`KotzigConjecture`).
- **Limits** (`VoronovskajaTypeFormula`, 6 checks): `bezierBernstein n α f x` evaluates
  `f (k / n)`, junk at `n = 0`, under `Tendsto … atTop`; the other side conditions hold.
- **Degenerate size**: `Fin (n - 1)` at `n = 0` (near-transversals of the empty latin square).
- **Function arguments must be defined everywhere**: `multiZeta s` diverges for non-admissible
  `s` (`[1]`), but the image `multiZeta '' {s | AdmissibleIndex s ∧ …}` only uses admissible ones
  (`ZagierMZV`, 2 checks), as Brennan in Wikipedia.
- **Integrand conditions outside the integration domain**: `∫ t in Icc (-l) l, ∫ x, ‖u t x‖ ^ 10`
  asks the inner integral to exist for every `t : ℝ`, but `u t` is only constrained on
  `[-l, l]` (`NLSCritical`).
- **Self-refuting**: `∑' i, c i = 1` for `c : ℕ → ℝ≥0` (`WeakTiling.problem_4_3`); the junk `0`
  of a non-summable `c` falsifies it.

## Sorries

2 `-- sorry:` for `DegreeSequencesTriangleFree.F 3` and `F 4` (an `sInf` over vertex counts): a
triangle-free graph with `χ = 3` (resp. `4`) and `f = 3` exists (the paper's 7- and 19-vertex
examples, Theorem 2 and Lemma 3); the statements themselves assert one.

## Ported

Four recursive local definitions refuse `@[well_defined for body]`; they carry `@[well_defined]`
(`-- ported:`) and are certified on their own, as `Gilbreath.d`: `CatchUpConjecture.valueAux`,
`MonochromaticQuantumGraph.vertices`, `pmSumListAux` (fuel-based perfect-matching sum), and
`ZagierMZV.zagierDim`. None has obligations beyond trivial ones.

## Findings about the checker and the tags

1. **`Fin.add` asks for no overflow** (`↑i + ↑j < n`), which fails in every statement that uses
   `Fin n` as `ℤ/n` (Cayley tables, cyclic shifts); 4 checks here, and `green_12` before. The
   wrap-around is the intended reading in all of them.
2. **Set integrals do not restrict their binder**: the conditions of the integrand of
   `∫ t in s, g t` are asked for every `t`, not for `t ∈ s` (`NLSCritical`); a stricter version of
   Greens' convolution finding. Adding `t ∈ s` (or a.e.) as hypothesis would certify it.
3. **`Matrix.specialOrthogonalGroup n R if IsUnit (2 : R)`**: `grind` does not prove
   `IsUnit (2 : ℝ)`; a `well_defined_iff` was needed (`Rupert`).
4. **`Polynomial.natDegree` of a monic polynomial**: `grind` does not use `Monic.ne_zero`
   (`CasasAlvero`, 4 checks; `wd_erdos` contains it, but after `wd_split`).
5. **Recursive definitions** (`for body` refused) appear in 4 of 32 files; all are total.
