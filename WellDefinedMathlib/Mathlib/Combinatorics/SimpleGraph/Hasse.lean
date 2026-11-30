module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Hasse`

Mirror of `Mathlib.Combinatorics.SimpleGraph.Hasse` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Combinatorics.SimpleGraph.Hasse`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.hasse.{u_1} (α : Type u_1) [Preorder α] : SimpleGraph α
--|   The Hasse diagram of an order as a simple graph. The graph of the covering relation.
-- total

--| def SimpleGraph.hasseDualIso.{u_1} {α : Type u_1} [Preorder α] :
--|    SimpleGraph.hasse αᵒᵈ ≃g SimpleGraph.hasse α
--|   `αᵒᵈ` and `α` have the same Hasse diagram.
-- total

--| def SimpleGraph.pathGraph (n : ℕ) : SimpleGraph (Fin n)
--|   The path graph on `n` vertices.
-- total

--| def SimpleGraph.Walk.pathGraphHomToSubgraph.{u_3} {V : Type u_3} {G : SimpleGraph V}
--|    {u v : V} (w : G.Walk u v) :
--|    SimpleGraph.pathGraph (w.length + 1) →g w.toSubgraph.coe
--|   The subgraph of a walk contains the path graph with the same number of vertices
-- total

--| def SimpleGraph.Walk.pathGraphHom.{u_3} {V : Type u_3} {G : SimpleGraph V} {u v : V}
--|    (w : G.Walk u v) : SimpleGraph.pathGraph (w.length + 1) →g G
--|   A walk induces a homomorphism from a path graph to the graph
-- total

--| def SimpleGraph.Walk.IsPath.pathGraphIsoToSubgraph.{u_3} {V : Type u_3} [DecidableEq V]
--|    {G : SimpleGraph V} {u v : V} {w : G.Walk u v} (hw : w.IsPath) :
--|    SimpleGraph.pathGraph (w.length + 1) ≃g w.toSubgraph.coe
--|   The subgraph of a path is isomorphic to the path graph with the same number of vertices
-- total

--| def SimpleGraph.Walk.IsPath.pathGraphCopy.{u_3} {V : Type u_3} [DecidableEq V]
--|    {G : SimpleGraph V} {u v : V} {w : G.Walk u v} (hw : w.IsPath) :
--|    (SimpleGraph.pathGraph (w.length + 1)).Copy G
--|   A path induces an injective homomorphism from a path graph to the graph
-- total

/-! ## Tags of operations not declared in this module -/
