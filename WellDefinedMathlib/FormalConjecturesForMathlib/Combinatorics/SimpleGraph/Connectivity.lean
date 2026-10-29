module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Connectivity
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Connectivity
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Subgraph
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Connectivity`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Connectivity` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Connectivity`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.InternallyDisjoint.{u_1} {V : Type u_1} {G : SimpleGraph V} {u v x y : V}
--|    (p : G.Walk u v) (q : G.Walk x y) : Prop
--|   Two walks are internally disjoint if they share no vertices other than their endpoints.
-- total

--| def SimpleGraph.InfinitelyConnected.{u_1} {V : Type u_1} (G : SimpleGraph V) : Prop
--|   We say a graph is infinitely connected if any two vertices are connected by infinitely many
--|   pairwise disjoint paths. Note that graphs with at most one vertex are not classed as
--|   infinitely connected.
-- total

--| def SimpleGraph.IsKConnected.{u_2} {V : Type u_2} [Fintype V] (G : SimpleGraph V)
--|    (k : ℕ) : Prop
--|   `G` is `k`-connected: it has more than `k` vertices, and it stays connected after the removal
--|   of any set of fewer than `k` vertices.
--|
--|   Mathlib has `SimpleGraph.IsEdgeConnected`, but it has no vertex connectivity.
-- total

--| def SimpleGraph.bfsStep.{u_1} {V : Type u_1} (G : SimpleGraph V) [Fintype V]
--|    [DecidableEq V] [DecidableRel G.Adj] (s : Finset V) : Finset V
--|   One round of breadth-first search: `G.bfsStep s` consists of the vertices of `s` together with
--|   their neighbours.
-- total

--| def SimpleGraph.bfsIterate.{u_1} {V : Type u_1} {G : SimpleGraph V} [Fintype V]
--|    [DecidableEq V] [DecidableRel G.Adj] : ℕ → Finset V → Finset V
--|   Iterate `G.bfsStep` at most `n` times, stopping as soon as no new vertex shows up.
-- Stopping early at a fixed point is the documented (honest) behaviour.
-- total

--| def SimpleGraph.reachableFinset.{u_1} {V : Type u_1} {G : SimpleGraph V} [Fintype V]
--|    [DecidableEq V] [DecidableRel G.Adj] (u : V) : Finset V
--|   The finset of vertices reachable from `u`, computed by breadth-first search.
-- total

/-! ## Tags of operations not declared in this module -/
