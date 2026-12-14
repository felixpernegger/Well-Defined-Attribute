module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SpanningTree
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Order.Archimedean.Real.Basic
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Clique
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Metric
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SpanningTree`

The tags that can first be stated in
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SpanningTree` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.Ls.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α)
--|    [DecidableRel G.Adj] : ℝ
--|   `Ls G` is the maximum number of leaves over all spanning trees of `G`. It is defined to be `0`
--|   when `G` is not connected.
-- Questionable: `0` for disconnected graphs is documented, but they have no
-- spanning tree whose leaves could be counted (`sSup ∅ = 0` in `ℝ`).
declare_well_defined {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] :
  SimpleGraph.Ls G if G.Connected by
  · obtain ⟨T, hle, hT⟩ := h_wd.exists_isTree_le
    refine ⟨_, SimpleGraph.toSubgraph T hle,
      ⟨SimpleGraph.toSubgraph.isSpanning T hle, ?_⟩, rfl⟩
    exact (SimpleGraph.Iso.isTree_iff
      (⟨Equiv.Set.univ α, Iff.rfl⟩ :
        (SimpleGraph.toSubgraph T hle).coe ≃g T)).2 hT
  · refine ⟨Fintype.card α, ?_⟩
    rintro _ ⟨T, -, rfl⟩
    exact Nat.cast_le.2 (Finset.card_le_univ _)

/-! ## Tags of operations not declared in this module -/
