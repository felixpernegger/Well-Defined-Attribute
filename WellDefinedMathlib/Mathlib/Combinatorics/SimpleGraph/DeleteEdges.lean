module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import all Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.DeleteEdges`

Mirror of `Mathlib.Combinatorics.SimpleGraph.DeleteEdges` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Combinatorics.SimpleGraph.DeleteEdges`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.deleteEdges.{u_1} {V : Type u_1} (G : SimpleGraph V) (s : Set (Sym2 V)) :
--|    SimpleGraph V
--|   Given a set of vertex pairs, remove all of the corresponding edges from the graph's edge set,
--|   if present.
--|
--|   See also: `SimpleGraph.Subgraph.deleteEdges`.
-- total

--| def SimpleGraph.deleteIncidenceSet.{u_1} {V : Type u_1} (G : SimpleGraph V) (x : V) :
--|    SimpleGraph V
--|   Given a vertex `x`, remove the edges incident to `x` from the edge set.
-- total

--| def SimpleGraph.DeleteFar.{u_1, u_2} {V : Type u_1} (G : SimpleGraph V) {𝕜 : Type u_2}
--|    [Ring 𝕜] [PartialOrder 𝕜] [Fintype ↑G.edgeSet] (p : SimpleGraph V → Prop) (r : 𝕜) :
--|    Prop
--|   A graph is `r`-*delete-far* from a property `p` if we must delete at least `r` edges from it
--|   to get a graph with the property `p`.
-- total

/-! ## Tags of operations not declared in this module -/
