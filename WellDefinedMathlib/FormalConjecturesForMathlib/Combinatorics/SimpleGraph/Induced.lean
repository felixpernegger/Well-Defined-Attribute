module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.largestInducedForestSize.{u_1} {α : Type u_1} (G : SimpleGraph α) : ℕ
--|   `largestInducedForestSize G` is the size of a largest induced forest of `G`.
-- `sSup` in `ℕ`: `0` if there are induced forests of every size. The `Fintype α` of the
-- section is not a parameter (unused), so `α` may be infinite. As `cliqueNum`.
declare_well_defined {α : Type*} (G : SimpleGraph α) :
  G.largestInducedForestSize if
    BddAbove {n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n} by
  · exact ⟨0, ∅, fun v _ => absurd v.2 (by simp), rfl⟩

--| def SimpleGraph.largestInducedBipartiteSubgraphSize.{u_1} {α : Type u_1}
--|    (G : SimpleGraph α) : ℕ
--|   `largestInducedBipartiteSubgraphSize G` is the size of a largest induced bipartite subgraph of
--|   `G`.
-- `sSup` in `ℕ`: `0` if there are induced bipartite subgraphs of every size; `α` may be
-- infinite (no `Fintype` parameter). As `cliqueNum`.
declare_well_defined {α : Type*} (G : SimpleGraph α) :
  G.largestInducedBipartiteSubgraphSize if
    BddAbove {n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n} by
  · exact ⟨0, ∅, ⟨SimpleGraph.Coloring.mk (fun v => absurd v.2 (by simp))
      fun {v} => absurd v.2 (by simp)⟩, rfl⟩

--| def SimpleGraph.computableLargestInducedBipartiteSubgraphSize.{u_1} {α : Type u_1}
--|    [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ
--|   Computable largest induced bipartite subgraph size via powerset enumeration.
-- Finite `sup` over the powerset.
-- total

--| def SimpleGraph.b.{u_1} {α : Type u_1} (G : SimpleGraph α) : ℝ
--|   `b G` is the number of vertices of a largest induced bipartite subgraph of `G`. Returned as a
--|   real number.
-- The cast of `largestInducedBipartiteSubgraphSize`, with its `sSup` junk.
declare_well_defined {α : Type*} (G : SimpleGraph α) :
  SimpleGraph.b G if BddAbove {n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n}

/-! ## Tags of operations not declared in this module -/
