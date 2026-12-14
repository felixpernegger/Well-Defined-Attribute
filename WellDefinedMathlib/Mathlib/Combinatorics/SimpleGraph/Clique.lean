module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Clique`

The tags that can first be stated in `Mathlib.Combinatorics.SimpleGraph.Clique` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.cliqueNum.{u_3} {α : Type u_3} (G : SimpleGraph α) : ℕ
--|   The maximum number of vertices in a clique of a graph `G`.
-- `sSup` in `ℕ`: `0` if the graph has cliques of every size.
declare_well_defined {α : Type*} (G : SimpleGraph α) :
  G.cliqueNum if BddAbove {n | ∃ s, G.IsNClique n s} by
  · exact ⟨0, ∅, by simp⟩

--| def SimpleGraph.indepNum.{u_3} {α : Type u_3} (G : SimpleGraph α) : ℕ
--|   The maximal number of vertices of an independent set in a graph `G`.
-- `sSup` in `ℕ`: `0` if the graph has independent sets of every size.
declare_well_defined {α : Type*} (G : SimpleGraph α) :
  G.indepNum if BddAbove {n | ∃ s, G.IsNIndepSet n s} by
  · exact ⟨0, ∅, by simp [SimpleGraph.isNIndepSet_iff]⟩

/-! ## Tags of operations not declared in this module -/
