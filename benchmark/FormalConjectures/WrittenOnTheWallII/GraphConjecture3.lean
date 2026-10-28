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

-- port: ported from `Archive/benchmark/FormalConjectures/WrittenOnTheWallII/GraphConjecture3.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Written on the Wall II - Conjecture 3

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
-/

/-! Mirrored from `FormalConjectures/WrittenOnTheWallII/GraphConjecture3.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/WrittenOnTheWallII/RESULTS.md` for the triage. -/

universe u

namespace WrittenOnTheWallII.GraphConjecture3

open SimpleGraph

variable {α : Type u} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 3](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

For a connected simple graph `G`, the number of leaves in a maximum spanning
tree satisfies `Ls(G) ≥ G.indepDominationNumber * MaxTemp(G)`, where `G.indepDominationNumber` is the independent
domination number and `MaxTemp(G)` is `max_v deg(v)/(n(G) - deg(v))`.
-/
@[category research solved, AMS 5]
theorem conjecture3 {G : SimpleGraph α} [DecidableRel G.Adj] [Nontrivial α] (h_conn : G.Connected) :
    G.indepDominationNumber * MaxTemp G ≤ Ls G := by
  sorry

#well_defined_obligations conjecture3
-- An independent set of maximum size dominates.
attribute [well_defined by
  all_goals first
    | (classical
       obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image
         (Finset.univ.filter fun D : Finset α => G.IsIndepSet (D : Set α)) Finset.card ⟨∅, by simp⟩
       simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD hmax
       refine ⟨D, hD, fun v => ?_⟩
       by_contra hv
       simp only [not_or, not_exists, not_and] at hv
       have := hmax (insert v D) (by
         rw [Finset.coe_insert, isIndepSet_iff, Set.pairwise_insert]
         exact ⟨hD, fun w hw _ => ⟨hv.2 w hw, fun h => hv.2 w hw h.symm⟩⟩)
       rw [Finset.card_insert_of_notMem hv.1] at this
       omega)
  ] conjecture3

-- Sanity checks

/-- The number of vertices of the two-vertex graph `K₂` is 2. -/
@[category test, AMS 5]
example : Fintype.card (Fin 2) = 2 := rfl

/-- In `K₂`, the temperature of vertex 0 is `deg(0) / (n - deg(0)) = 1 / 1 = 1`. -/
@[category test, AMS 5]
example : temp_v (⊤ : SimpleGraph (Fin 2)) ⟨0, by omega⟩ = 1 := by
  unfold temp_v
  have hdeg : (⊤ : SimpleGraph (Fin 2)).degree ⟨0, by omega⟩ = 1 := rfl
  rw [show Fintype.card (Fin 2) = 2 from rfl, hdeg]
  norm_num

end WrittenOnTheWallII.GraphConjecture3
