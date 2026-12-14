# Paper problems: results

The 32 files of `benchmark/FormalConjectures/Paper/` (source, setup and markers:
`benchmark/README.md`; formal-conjectures commit `12eb5ac3`): 130 statement checks (the main
statements, tagged `category research …` or `textbook`, plus the 4 recursive local definitions
`CatchUpConjecture.valueAux`, `MonochromaticQuantumGraph.vertices`, `pmSumListAux`,
`ZagierMZV.zagierDim`, certified on their own), and 74 local definitions checked against their
explicit conditions where they are declared. `status.tsv` is the last run
(`python3 scripts/benchmark.py run paper`).

**117 of the 130 statements are certified (2 through a `sorry`), 13 fail; 1 definition fails its
own check; every failure is triaged.** No statement is false, vacuous or weaker than intended
because of junk.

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

Local definitions with `if []` (always defined), proved in the `by` block of their
`@[well_defined …]`: `DeGiorgi_conclusion` (10 checks: `n ≥ 1`, a bounded solution is `C²` hence
line differentiable, subspaces of `ℝ^n` are finite-dimensional), `HasDistinctConjClassSizes` (2:
classes of a finite group are finite), `IsWeakTilingMeasure` (2: `t ↦ 1_Ω (x - t)` is the indicator
of a bounded set, of finite measure for a locally finite `ν`), `IsTwinPrime` (`p - 2` only for
primes), `Rupert.SO3` (`IsUnit (2 : ℝ)`). Other `by` blocks: `NLSCritical.energy` and `L10_local`
(`CompleteSpace ℝ` of the Bochner integral, `0 ≤ Complex.normSq`),
`VoronovskajaTypeFormula.bezierBias` (`IsProbabilityMeasure (gaussianReal 0 1)`,
`0 ≤ cdf … t ≤ 1`).

Proofs in `attribute [well_defined by …]`: monic polynomials are nonzero (`CasasAlvero`, 4), the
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
- **Integrand conditions outside the integration domain**: `∫ t in Icc (-l) l, ∫ x, ‖u t x‖ ^ 10`
  asks the inner integral to exist for every `t : ℝ`, but `u t` is only constrained on
  `[-l, l]` (`NLSCritical`).
- **Self-refuting**: `∑' i, c i = 1` for `c : ℕ → ℝ≥0` (`WeakTiling.problem_4_3`); the junk `0`
  of a non-summable `c` falsifies it.

## Notes on the checks

- **`ZagierMZV`**: `multiZeta s` diverges for non-admissible `s` (`[1]`), but the image
  `multiZeta '' {s | AdmissibleIndex s ∧ …}` only uses admissible ones. This junk, a function
  argument of the image, is in `mzvSetOfWeight` and is reported there, so the definition fails
  itself (`junk, benign`). `zagier_conjecture` and `zagier_upper_bound` are certified by hand: the
  remaining obligation `Module.rank ℚ (mzvSpanOfWeight n) < ℵ₀` follows from the lemmas
  `finite_admissible_weight` (finitely many admissible indices of weight `n`) and
  `rank_mzvSpanOfWeight_lt`. A junk bound inside a definition (an image, a set) fails the
  definition itself, as for constants.
- **`DegreeSequencesTriangleFree.F`** carries `@[well_defined if [Nonempty, BddBelow] …]` and is
  checked where declared (a definition check, which passes). Its uses `F_three`, `F_four_le` keep
  their `sorry`s, one goal per condition: `BddBelow` by `OrderBot.bddBelow`, nonemptiness sorried.
- `NLSCritical.energy` and `L10_local`: `0 ≤ Complex.normSq (u x)` (of `‖u x‖`) is proved in the
  `by` block. `WeakTiling.HasBoundedDensity`: a trivial condition `Finite → Finite` is dropped.
- Four recursive local definitions carry `@[well_defined]` and are certified on their own
  (`CatchUpConjecture.valueAux`, `MonochromaticQuantumGraph.vertices`, `pmSumListAux` (fuel-based
  perfect-matching sum), `ZagierMZV.zagierDim`); none has obligations beyond trivial ones.

## Sorries

2 `-- sorry:` for `DegreeSequencesTriangleFree.F 3` and `F 4` (an `sInf` over vertex counts): a
triangle-free graph with `χ = 3` (resp. `4`) and `f = 3` exists (the paper's 7- and 19-vertex
examples, Theorem 2 and Lemma 3); the statements themselves assert one.

## Findings

1. **Instance conditions are obligations**: `CompleteSpace ℝ` (integral tag) and
   `IsProbabilityMeasure` are not closed by `grind`; `infer_instance` in the `by` block does.
2. **A statement also checks the well-definedness of the instantiated conditions** of the
   definitions it uses (e.g. `NLS_apriori` gets `CompleteSpace ℝ` and `0 ≤ normSq` from the
   integrals inside `L10_local`'s conditions).
3. **`Fin.add` asks for no overflow** (`↑i + ↑j < n`), which fails in every statement that uses
   `Fin n` as `ℤ/n` (Cayley tables, cyclic shifts); 4 checks here, and `green_12` in Green's
   problems. The wrap-around is the intended reading in all of them.
4. **Set integrals do not restrict their binder**: the conditions of the integrand of
   `∫ t in s, g t` are asked for every `t`, not for `t ∈ s` (`NLSCritical`); a stricter version of
   Green's convolution finding. Adding `t ∈ s` (or a.e.) as hypothesis would certify it.
5. **`Matrix.specialOrthogonalGroup n R if IsUnit (2 : R)`**: `grind` does not prove
   `IsUnit (2 : ℝ)`; a hand proof is needed (`Rupert`).
6. **`Polynomial.natDegree` of a monic polynomial**: `grind` does not use `Monic.ne_zero`
   (`CasasAlvero`, 4 checks; `wd_erdos` contains it, but after `wd_split`).
