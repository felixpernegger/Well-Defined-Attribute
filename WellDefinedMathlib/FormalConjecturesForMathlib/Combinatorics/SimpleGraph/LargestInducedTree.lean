module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Clique
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Metric
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree`

The tags that can first be stated in
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.largestInducedTreeSize.{u_1} {α : Type u_1} (G : SimpleGraph α) : ℕ
--|   `largestInducedTreeSize G` is the number of vertices in a largest induced subtree of `G`. A
--|   tree is a connected acyclic graph; an induced tree is an induced subgraph that is a tree.
-- `sSup` in `ℕ`: junk `0` if induced trees of unbounded size exist, which needs infinitely
-- many vertices (`Fintype α` is not part of the signature). `Finite α` is a sufficient
-- condition.
-- Questionable: without vertices there is no induced tree (a tree is nonempty), so `0` is the
-- `sSup ∅` junk, not the size of a largest tree; `Nonempty α` excludes it.
declare_well_defined {α : Type*} (G : SimpleGraph α) :
  SimpleGraph.largestInducedTreeSize G if [Finite α, Nonempty α] by
  · have := Fintype.ofFinite α
    exact ⟨Fintype.card α, fun n ⟨s, hs, _⟩ => hs ▸ s.card_le_univ⟩

/-! ## Tags of operations not declared in this module -/
