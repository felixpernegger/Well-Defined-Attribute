module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WellTotallyDominated
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WellTotallyDominated
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WellTotallyDominated`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WellTotallyDominated` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WellTotallyDominated`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.IsTotalDominatingSet.{u_1} {α : Type u_1} (G : SimpleGraph α)
--|    [DecidableRel G.Adj] (S : Finset α) : Prop
--|   A set `S` is a total dominating set of `G` if every vertex has a neighbor in `S`.
-- total

--| def SimpleGraph.IsMinimalTotalDominatingSet.{u_1} {α : Type u_1} (G : SimpleGraph α)
--|    [DecidableRel G.Adj] (S : Finset α) : Prop
--|   A total dominating set `S` is minimal if no proper subset of `S` is also a total dominating
--|   set.
-- total

--| def SimpleGraph.IsWellTotallyDominated.{u_1} {α : Type u_1} (G : SimpleGraph α)
--|    [DecidableRel G.Adj] : Prop
--|   A graph `G` is well totally dominated if every minimal total dominating set has the same
--|   cardinality.
-- total

--| def SimpleGraph.pendantVertices.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α)
--|    [DecidableRel G.Adj] : Finset α
--|   The set of pendant vertices (leaves) of `G`: vertices of degree 1.
-- total

/-! ## Tags of operations not declared in this module -/
