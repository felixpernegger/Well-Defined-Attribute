module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import all Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Subgraph
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph`

Mirror of `Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance SimpleGraph.Subgraph.instCoePreconnectedPreconnectedElemVertsCoe.{u} {V : Type u}
--|    {G : SimpleGraph V} {H : G.Subgraph} : Coe H.Preconnected H.coe.Preconnected

--| instance SimpleGraph.Subgraph.instCoeFunPreconnectedForallForallReachableElemVertsCoe.{u}
--|    {V : Type u} {G : SimpleGraph V} {H : G.Subgraph} :
--|    CoeFun H.Preconnected fun x ↦ ∀ (u v : ↑H.verts), H.coe.Reachable u v

--| instance SimpleGraph.Subgraph.instCoeConnectedConnectedElemVertsCoe.{u} {V : Type u}
--|    {G : SimpleGraph V} {H : G.Subgraph} : Coe H.Connected H.coe.Connected

--| instance SimpleGraph.Subgraph.instCoeFunConnectedForallForallReachableElemVertsCoe.{u}
--|    {V : Type u} {G : SimpleGraph V} {H : G.Subgraph} :
--|    CoeFun H.Connected fun x ↦ ∀ (u v : ↑H.verts), H.coe.Reachable u v

--| abbrev SimpleGraph.ConnectedComponent.toSubgraph.{u} {V : Type u} {G : SimpleGraph V}
--|    (C : G.ConnectedComponent) : G.Subgraph
--|   The induced subgraph of a connected component.
-- total

--| def SimpleGraph.Walk.toSubgraph.{u} {V : Type u} {G : SimpleGraph V} {u v : V} :
--|    G.Walk u v → G.Subgraph
--|   The subgraph consisting of the vertices and edges of the walk.
-- total

--| def SimpleGraph.Walk.mapToSubgraph.{u} {V : Type u} {G : SimpleGraph V} {u v : V}
--|    (w : G.Walk u v) : w.toSubgraph.coe.Walk ⟨u, ⋯⟩ ⟨v, ⋯⟩
--|   Map a walk to its own subgraph.
-- total

/-! ## Tags of operations not declared in this module -/
