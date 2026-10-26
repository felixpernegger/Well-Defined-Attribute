/-
Copyright 2026 The Formal Conjectures Authors.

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

-- port: ported from `old/benchmark/FormalConjectures/ErdosProblems/104.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 104

*References:*
- [erdosproblems.com/104](https://www.erdosproblems.com/104)
- [El84] Elekes, G., *{$n$} points in the plane can determine $n^{3/2}$ unit circles*. Combinatorica
  (1984), 131.
- [Er75h] Erdős, P., *Some problems on elementary geometry*. Austral. Math. Soc. Gaz. (1975), 2-3.
- [Er81d] Erdős, P., *Some applications of graph theory and combinatorial methods to number theory
  and geometry*. Algebraic methods in graph theory, Vol. I, II (Szeged, 1978) (1981), 137-148.
- [Er92e] Erdős, Pál, *Some Unsolved problems in Geometry, Number Theory and Combinatorics*. Eureka
  (1992), 44-48.
- [HaMe86] Harborth, Heiko and Mengersen, Ingrid, *Point sets with many unit circles*. Discrete
  Math. (1986), 193--197.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/104.lean` (formal-conjectures) by
`old/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`old/benchmark/README.md` for the source and the markers, and
`old/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter
open scoped EuclideanGeometry

namespace Erdos104

open EuclideanGeometry

/-- The number of distinct unit circles containing at least three points of `P`. -/
@[well_defined if [∀ (s : EuclideanGeometry.Sphere (ℝ^(2 : ℕ))), s.radius = (1 : ℝ) → Set.Finite (α := ℝ^(2 : ℕ)) {p : ℝ^(2 : ℕ) | p ∈ (↑P : Set (ℝ^(2 : ℕ))) ∧ p ∈ s},
    Set.Finite (α := EuclideanGeometry.Sphere (ℝ^(2 : ℕ))) {s : EuclideanGeometry.Sphere (ℝ^(2 : ℕ)) | s.radius = (1 : ℝ) ∧ (3 : ℕ) ≤ Set.ncard (α := ℝ^(2 : ℕ)) {p : ℝ^(2 : ℕ) | p ∈ (↑P : Set (ℝ^(2 : ℕ))) ∧ p ∈ s}}]
  by all_goals try wd_conds]
noncomputable def unitCircleCount (P : Finset ℝ²) : ℕ :=
  Set.ncard {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}

/-- The set of unit-circle counts attained by configurations of `n` points in the plane. -/
@[well_defined if [∀ (k : ℕ) (P : Finset (ℝ^(2 : ℕ))), P.card = n → well_defined% (Erdos104.unitCircleCount P)]
  by all_goals try wd_conds]
noncomputable def possibleUnitCircleCounts (n : ℕ) : Set ℕ :=
  {k | ∃ P : Finset ℝ², P.card = n ∧ unitCircleCount P = k}

/-- The maximum number of qualifying unit circles attained by a configuration of `n` points. -/
@[well_defined if [well_defined% (Erdos104.possibleUnitCircleCounts n),
    (Erdos104.possibleUnitCircleCounts n).Nonempty,
    BddAbove (Erdos104.possibleUnitCircleCounts n)]
  by all_goals try wd_conds]
noncomputable def maxUnitCircleCount (n : ℕ) : ℕ :=
  sSup (possibleUnitCircleCounts n)

/--
Given $n$ points in $\mathbb{R}^2$ the number of distinct unit circles containing at least three points is $o(n^2)$.
-/
@[category research open, AMS 52]
theorem erdos_104 :
    (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

#well_defined_obligations erdos_104
attribute [well_defined] erdos_104

end Erdos104
