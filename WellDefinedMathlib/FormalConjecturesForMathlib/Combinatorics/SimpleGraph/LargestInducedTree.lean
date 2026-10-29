module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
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
  · obtain ⟨v⟩ := h_wd_2
    refine ⟨1, {v}, rfl, ?_⟩
    have : Nonempty (({v} : Finset α) : Set α) := ⟨⟨v, by simp⟩⟩
    have : Subsingleton (({v} : Finset α) : Set α) := by simp
    exact .of_subsingleton
  · have := Fintype.ofFinite α
    exact ⟨Fintype.card α, fun n ⟨s, hs, _⟩ => hs ▸ s.card_le_univ⟩

/-! ## Tags of operations not declared in this module -/
