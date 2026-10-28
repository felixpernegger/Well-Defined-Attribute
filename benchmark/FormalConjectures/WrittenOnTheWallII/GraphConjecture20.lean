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

-- port: ported from `Archive/benchmark/FormalConjectures/WrittenOnTheWallII/GraphConjecture20.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Written on the Wall II - Conjecture 20

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
-/

/-! Mirrored from `FormalConjectures/WrittenOnTheWallII/GraphConjecture20.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/WrittenOnTheWallII/RESULTS.md` for the triage. -/

namespace WrittenOnTheWallII.GraphConjecture20

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/--
WOWII [Conjecture 20](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

For a simple connected graph `G`, `b(G) ≥ n(G) / ⌊deg_avg(G)⌋`, where `b(G)` is
the size of a largest induced bipartite subgraph, `n(G)` is the number of vertices,
and `deg_avg(G) = (∑ v, deg(v)) / n(G)` is the average degree.
-/
@[category research solved, AMS 5]
theorem conjecture20 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let deg_avg : ℝ := (∑ v : α, (G.degree v : ℝ)) / (Fintype.card α : ℝ)
    (Fintype.card α : ℝ) / (⌊deg_avg⌋ : ℝ) ≤ (b G : ℝ) := by
  sorry

#well_defined_obligations conjecture20
-- The average degree is at least `1`: every vertex of a connected nontrivial graph has a neighbour.
attribute [well_defined by
  all_goals first
    | exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
    | exact ⟨Fintype.card _, by rintro _ ⟨s, -, rfl⟩; exact s.card_le_univ⟩
    | (apply ne_of_gt
       rw [Int.cast_pos, Int.floor_pos, le_div_iff₀ (by exact_mod_cast Fintype.card_pos), one_mul]
       have : ∀ v ∈ Finset.univ, (1 : ℝ) ≤ G.degree v := fun v _ => by
         exact_mod_cast ‹G.Connected›.preconnected.degree_pos_of_nontrivial v
       simpa using Finset.card_nsmul_le_sum _ _ 1 this)
  ] conjecture20

-- Sanity checks

/-- The number of vertices of `K₃` is 3. -/
@[category test, AMS 5]
example : Fintype.card (Fin 3) = 3 := by decide

/-- The average degree of `K₃` is 2 (every vertex has degree 2 in the complete graph on 3 vertices). -/
@[category test, AMS 5]
example : averageDegree (⊤ : SimpleGraph (Fin 3)) = 2 := by
  unfold averageDegree; simp [Fintype.card_fin]

end WrittenOnTheWallII.GraphConjecture20
