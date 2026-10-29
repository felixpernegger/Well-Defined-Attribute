module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.IsDecomposition.{u_1} {V : Type u_1} (G : SimpleGraph V)
--|    (D : Finset G.Subgraph) : Prop
--|   `D` is a decomposition of `G` into edge-disjoint subgraphs: the edge sets of the members of
--|   `D` are pairwise disjoint and their union is the edge set of `G`.
-- total

/-! ## Tags of operations not declared in this module -/
