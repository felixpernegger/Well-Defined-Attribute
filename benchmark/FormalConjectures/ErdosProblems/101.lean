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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/101.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 101

*Reference:* [erdosproblems.com/101](https://www.erdosproblems.com/101)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/101.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos101

open EuclideanGeometry Filter Asymptotics

/--
The set of lines in $\mathbb{R}^2$ containing exactly $k$ points from a given set $S$.
-/
@[well_defined if [∀ (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (2 : ℕ)))), Membership.mem (γ := Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (2 : ℕ))))) {x : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (2 : ℕ))) | ∃ p ∈ S, ∃ q ∈ S, ∃ (_ : p ≠ q), line[ℝ, p, q] = x} L → ((↑L : Set (EuclideanSpace ℝ (Fin (2 : ℕ)))) ∩ S).Finite]
  by all_goals try wd_conds]
noncomputable def linesWithPointsFor (k : ℕ) (S : Set ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  let determined_lines := { affineSpan ℝ {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determined_lines | (↑L ∩ S).ncard = k }

/--
The maximum number of lines containing exactly $4$ points among all sets $S$ of $n$
points in $\mathbb{R}^2$ satisfying the condition that no five points are collinear.
-/
-- self-guarding: `S.ncard = n` comes before the guard `S.Finite`; an infinite `S` (`ncard = 0`) is
-- excluded by that guard anyway.
-- port: dropped the dumped conditions `∀ x S, S.ncard = n → S.Finite → … → (linesWithPointsFor 4
-- S).Finite` and the conditions of `linesWithPointsFor` (true, proved below).
@[well_defined if [Set.Nonempty (α := ℕ) {x : ℕ | ∃ (S : Set (EuclideanSpace ℝ (Fin (2 : ℕ)))) (_ : S.ncard = n) (_ : S.Finite) (_ : EuclideanGeometry.NonCollinearFor (5 : ℕ) S), (Erdos101.linesWithPointsFor (4 : ℕ) S).ncard = x},
    BddAbove (α := ℕ) {x : ℕ | ∃ (S : Set (EuclideanSpace ℝ (Fin (2 : ℕ)))) (_ : S.ncard = n) (_ : S.Finite) (_ : EuclideanGeometry.NonCollinearFor (5 : ℕ) S), (Erdos101.linesWithPointsFor (4 : ℕ) S).ncard = x}]
  by all_goals try first
    | wd_conds
    | exact fun L _ => Set.Finite.inter_of_right ‹S.Finite› _
    | (intros
       apply Set.Finite.subset
         ((Set.Finite.prod ‹S.Finite› ‹S.Finite›).image fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])
       intro L hL
       obtain ⟨⟨p, hp, q, hq, -, rfl⟩, -⟩ := hL
       exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩)]
noncomputable def numLinesWithFourPointMax (n : ℕ) : ℕ :=
  sSup {((linesWithPointsFor 4 S).ncard)| (S : Set ℝ²)
    (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)}

/--
Given $n$ points in $\mathbb{R}^2$, no five of which are on a line, the number of
lines containing four points is $o(n^2)$.
-/
@[category research open, AMS 52]
theorem erdos_101 : (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  sorry

#well_defined_obligations erdos_101
attribute [well_defined by all_goals try wd_eventually] erdos_101

-- TODO(firsching): formalize other results from the additional material

end Erdos101
