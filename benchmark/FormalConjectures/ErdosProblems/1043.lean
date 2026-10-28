/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjecturesUtil
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/1043.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 1043

*References:*
- [erdosproblems.com/1043](https://www.erdosproblems.com/1043)
- [EHP58] Erdős, P. and Herzog, F. and Piranian, G., Metric properties of polynomials. J.
  Analyse Math. (1958), 125-148.
- [Po59] Pommerenke, Ch., On some problems by Erdős, Herzog and Piranian. Michigan Math. J.
  (1959), 221-225.
- [Po61] Pommerenke, Ch., On metric properties of complex polynomials. Michigan Math. J. (1961),
  97-115.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/1043.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos1043

open MeasureTheory Polynomial

/-- The set $\{ z \in \mathbb{C} : \lvert f(z)\rvert\leq 1\}$ -/
@[well_defined if [∀ (z : ℂ), (0 : ℝ) ≤ (Complex.normSq : ℂ → ℝ) (Polynomial.eval z f)]
  by all_goals try wd_conds]
def levelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ ≤ 1}

/--
**Erdős Problem 1043**:
Let $f\in \mathbb{C}[x]$ be a monic polynomial.
Must there exist a straight line $\ell$ such that the projection of
$$\{ z: \lvert f(z)\rvert\leq 1\}$$
onto $\ell$ has measure at most $2$?

Pommerenke [Po61] proved that the answer is no.

The projection onto the line $\ell = \mathbb{R} u$ is measured with the Lebesgue measure of that
line, so `volume` of the projected set is its length.

This was formalized in Lean by Alexeev using Aristotle.
-/
@[category research solved, AMS 28 30,
formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/main/src/v4.24.0/ErdosProblems/Erdos1043.lean",
formal_proof using formal_conjectures at "https://github.com/XC0R/formal-conjectures/blob/7db17471701f15b125d1c36bc1fa5bb9b702d6be/FormalConjectures/ErdosProblems/1043.lean#L214"]
theorem erdos_1043 :
    answer(False) ↔ ∀ (f : ℂ[X]), f.Monic → f.degree ≥ 1 →
      ∃ (u : ℂ), ‖u‖ = 1 ∧
      volume ((ℝ ∙ u).orthogonalProjectionOnto '' levelSet f) ≤ 2 := by
  sorry

#well_defined_obligations erdos_1043
attribute [well_defined by
  all_goals wd_lt_tactics
  ] erdos_1043

/--
On the other hand, Pommerenke also proved there always exists a line such that the projection has
measure at most 3.3.
-/
@[category research solved, AMS 28 30]
theorem erdos_1043.variants.weak :
    ∀ (f : ℂ[X]), f.Monic → f.degree ≥ 1 →
      ∃ (u : ℂ), ‖u‖ = 1 ∧
      volume ((ℝ ∙ u).orthogonalProjectionOnto '' levelSet f) ≤ 3.3 := by
  sorry

#well_defined_obligations erdos_1043.variants.weak
attribute [well_defined by
  all_goals wd_lt_tactics
  ] erdos_1043.variants.weak

end Erdos1043
