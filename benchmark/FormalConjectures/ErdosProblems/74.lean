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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/74.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 74

*Reference:* [erdosproblems.com/74](https://www.erdosproblems.com/74)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/74.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter SimpleGraph

open scoped Topology Real

namespace Erdos74

open Erdos74

universe u
variable {V : Type u}

/--
For a given subgraph `A`, this is the set of all numbers `k` such that `A` can be made
bipartite by deleting `k` edges.
-/
-- port: dropped the dummy binder `∀ (x : ℕ)` of the dumped condition.
@[well_defined if [∀ E ⊆ A.edgeSet, (A.deleteEdges E).coe.IsBipartite → E.Finite]
]
def SimpleGraph.edgeDistancesToBipartite {G : SimpleGraph V} (A : G.Subgraph) : Set ℕ :=
  { (E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ A.edgeSet) (_ : IsBipartite (A.deleteEdges E).coe)}

set_option backward.isDefEq.respectTransparency false in
/--
The set of edge distances to a bipartite graph is always non-empty because deleting all edges
from a graph makes it bipartite.
-/
@[category test, AMS 5]
theorem SimpleGraph.edgeDistancesToBipartite_nonempty {G : SimpleGraph V} (A : G.Subgraph) :
    SimpleGraph.edgeDistancesToBipartite A |>.Nonempty := by
  dsimp only [edgeDistancesToBipartite,Set.nonempty_def]
  refine ⟨_, A.edgeSet, fun _ a ↦ a, ?_, rfl⟩
  use fun _ => 0
  simp

/--
The minimum number of edges that must be deleted from a subgraph `A` to make it bipartite.
-/
-- port: `Nonempty` (`edgeDistancesToBipartite_nonempty`) and `BddBelow` (on `ℕ`) are proved
-- instead of being conditions.
@[well_defined if [well_defined% (Erdos74.SimpleGraph.edgeDistancesToBipartite A)]
  by all_goals first
    | wd_conds
    | exact SimpleGraph.edgeDistancesToBipartite_nonempty A
    | exact OrderBot.bddBelow _]
noncomputable def SimpleGraph.minEdgeDistToBipartite {G : SimpleGraph V} (A : G.Subgraph) : ℕ :=
  sInf <| SimpleGraph.edgeDistancesToBipartite A

/--
For a graph `G` and a number `n`, this is the set of `minEdgeDistToBipartite A` for all
induced subgraphs `A` of `G` on `n` vertices.
-/
-- junk, benign: `A.verts.ncard` is checked before the guard `A.verts.Finite` that follows it
-- (old: at `erdos_74.variants.sqrt`). The other obligation holds: `E ⊆ A.edgeSet` is finite when
-- `A.verts` is.
-- port: dropped the dumped conditions (`∀ A, A.verts.Finite` is false for infinite `V`); the
-- conditions of `minEdgeDistToBipartite` are proved.
@[well_defined by
  all_goals try
    rename_i hA
    intro E hE _
    have := hA.to_subtype
    exact ((Set.toFinite A.coe.edgeSet).image _).subset
      (by rwa [Subgraph.image_coe_edgeSet_coe])]
def SimpleGraph.subgraphEdgeDistsToBipartite (G : SimpleGraph V) (n : ℕ) : Set ℕ :=
  { (SimpleGraph.minEdgeDistToBipartite A) |
    (A : Subgraph G) (_ : A.verts.ncard = n) (_ : A.verts.Finite) }

set_option backward.isDefEq.respectTransparency false in
/--
The set of minimum edge distances to bipartite for subgraphs of size `n` is bounded above.
A graph on `n` vertices has at most `n choose 2` edges, and deleting all of them
makes the graph bipartite, providing a straightforward upper bound.
-/
@[category test, AMS 5]
theorem SimpleGraph.subgraphEdgeDistsToBipartite_bddAbove (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  use n.choose 2
  simp only [upperBounds, Set.mem_ofPred_eq, SimpleGraph.subgraphEdgeDistsToBipartite,
    SimpleGraph.minEdgeDistToBipartite, SimpleGraph.edgeDistancesToBipartite]
  intro m h
  replace ⟨A, ⟨hn, h_fin, h⟩⟩ := h
  rw [← h]
  have : A.edgeSet.ncard ≤ n.choose 2 := by
    rw [← hn]
    have := h_fin.fintype
    have := Fintype.ofFinite ↑A.coe.edgeSet
    convert (A.coe).card_edgeFinset_le_card_choose_two
    · rw [← Set.ncard_coe_finset A.coe.edgeFinset, coe_edgeFinset A.coe, ← Subgraph.image_coe_edgeSet_coe A]
      exact (Set.ncard_image_iff (Set.toFinite A.coe.edgeSet)).mpr <|
        Function.Injective.injOn <| Sym2.map.injective Subtype.coe_injective
    · rw [Set.ncard_eq_toFinset_card _ h_fin, Set.Finite.card_toFinset]
  refine le_trans ?_ this
  apply Nat.sInf_le
  simp only [Subgraph.deleteEdges_verts, exists_prop, Set.mem_ofPred_eq]
  use A.edgeSet
  refine ⟨by rfl, ?_, rfl⟩
  use fun _ => 0
  simp

/--
For a given graph $G$ and size $n$, this defines the smallest number $k$
such that any subgraph of $G$ on $n$ vertices can be made bipartite by deleting
at most $k$ edges.

This value is optimal because it is the maximum of `minEdgeDistToBipartite` taken
over all $n$-vertex subgraphs. This means there exists at least one $n$-vertex
subgraph that requires exactly this many edge deletions.
This is Definition 3.1 in [EHS82].

[EHS82] Erdős, P. and Hajnal, A. and Szemerédi, E.,
  *On almost bipartite large chromatic graphs* Theory and practice of combinatorics (1982), 117-123.
-/
-- port: `BddAbove` (`subgraphEdgeDistsToBipartite_bddAbove`) is proved instead of being a
-- condition.
@[well_defined if [(Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n).Nonempty]
  by all_goals first
    | wd_conds
    | exact SimpleGraph.subgraphEdgeDistsToBipartite_bddAbove G n]
noncomputable def SimpleGraph.maxSubgraphEdgeDistToBipartite
    (G : SimpleGraph V) (n : ℕ) : ℕ := sSup <| SimpleGraph.subgraphEdgeDistsToBipartite G n

/--
Let $f(n)\to \infty$ possibly very slowly.
Is there a graph of infinite chromatic number such that every finite subgraph on $n$
vertices can be made bipartite by deleting at most $f(n)$ edges?

The answer is no. A machine-checked disproof constructs a function $f(n) \to \infty$ for which
every graph satisfying this local deletion bound has finite chromatic number.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/tadamcz/erdos74/blob/e127ee587c7c91267eecdb3569443d2b0ad64b52/Erdos74/Resolutions/Erdos74_118usd_22h.lean#L2511"]
theorem erdos_74 : answer(False) ↔ ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
    (∃ (V : Type u) (G : SimpleGraph V), G.chromaticNumber = ⊤ ∧
    ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) := by
  sorry

#well_defined_obligations erdos_74
attribute [well_defined by
  all_goals try wd_eventually
  -- `χ(G) = ⊤` makes `V` infinite, so it has an induced subgraph on `n` vertices.
  have : Infinite V := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have := Fintype.ofFinite V
    exact G.chromaticNumber_ne_top_iff_exists.2 ⟨_, G.colorable_of_fintype⟩ ‹_›
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq V n
  exact ⟨_, (⊤ : G.Subgraph).induce s, by simp [hs], s.finite_toSet, rfl⟩
  ] erdos_74

/--
Is there a graph of infinite chromatic number such that every finite subgraph on $n$
vertices can be made bipartite by deleting at most $\sqrt{n}$ edges?
-/
@[category research open, AMS 5]
theorem erdos_74.variants.sqrt : answer(sorry) ↔
    ∃ (V : Type u) (G : SimpleGraph V), G.chromaticNumber = ⊤ ∧
    ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ (n : ℝ).sqrt := by
  sorry

-- port: the junk of `subgraphEdgeDistsToBipartite` is reported at its definition (old: `junk,
-- benign` here: `A.verts.ncard` before the guard `A.verts.Finite`).
#well_defined_obligations erdos_74.variants.sqrt
attribute [well_defined by
  -- `χ(G) = ⊤` makes `V` infinite, so it has an induced subgraph on `n` vertices.
  have : Infinite V := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have := Fintype.ofFinite V
    exact G.chromaticNumber_ne_top_iff_exists.2 ⟨_, G.colorable_of_fintype⟩ ‹_›
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq V n
  exact ⟨_, (⊤ : G.Subgraph).induce s, by simp [hs], s.finite_toSet, rfl⟩
  ] erdos_74.variants.sqrt

-- TODO(firsching): add the remaining statements/comments

end Erdos74
