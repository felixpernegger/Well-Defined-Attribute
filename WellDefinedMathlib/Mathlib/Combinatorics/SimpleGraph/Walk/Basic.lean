module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import all Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Basic
public import WellDefinedMathlib.Mathlib.Data.Finset.Lattice.Fold

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Walk.Basic`

Mirror of `Mathlib.Combinatorics.SimpleGraph.Walk.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Combinatorics.SimpleGraph.Walk.Basic`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.instDecidableEqWalk.decEq.{u_1} {V✝ : Type u_1} {G✝ : SimpleGraph V✝}
--|    {a✝ a✝¹ : V✝} [DecidableEq V✝] (x✝ x✝¹ : G✝.Walk a✝ a✝¹) : Decidable (x✝ = x✝¹)
-- total

--| def SimpleGraph.Adj.toWalk.{u} {V : Type u} {G : SimpleGraph V} {u v : V}
--|    (h : G.Adj u v) : G.Walk u v
--|   The one-edge walk associated to a pair of adjacent vertices.
-- total

--| abbrev SimpleGraph.Walk.nil'.{u} {V : Type u} {G : SimpleGraph V} (u : V) : G.Walk u u
--|   Pattern to get `Walk.nil` with the vertex as an explicit argument.
-- total

--| abbrev SimpleGraph.Walk.cons'.{u} {V : Type u} {G : SimpleGraph V} (u v w : V)
--|    (h : G.Adj u v) (p : G.Walk v w) : G.Walk u w
--|   Pattern to get `Walk.cons` with the vertices as explicit arguments.
-- total

--| def SimpleGraph.Walk.length.{u} {V : Type u} {G : SimpleGraph V} {u v : V} :
--|    G.Walk u v → ℕ
--|   The length of a walk is the number of edges/darts along it.
-- total

--| def SimpleGraph.Walk.support.{u} {V : Type u} {G : SimpleGraph V} {u v : V} :
--|    G.Walk u v → List V
--|   The `support` of a walk is the list of vertices it visits in order.
-- total

--| def SimpleGraph.Walk.darts.{u} {V : Type u} {G : SimpleGraph V} {u v : V} :
--|    G.Walk u v → List G.Dart
--|   The `darts` of a walk is the list of darts it visits in order.
-- total

--| def SimpleGraph.Walk.edges.{u} {V : Type u} {G : SimpleGraph V} {u v : V}
--|    (p : G.Walk u v) : List (Sym2 V)
--|   The `edges` of a walk is the list of edges it visits in order. This is defined to be the list
--|   of edges underlying `SimpleGraph.Walk.darts`.
-- total

--| def SimpleGraph.Walk.edgeSet.{u} {V : Type u} {G : SimpleGraph V} {u v : V}
--|    (p : G.Walk u v) : Set (Sym2 V)
--|   The `Set` of edges of a walk.
-- total

--| def SimpleGraph.Walk.notNilRec.{u, u_1} {V : Type u} {G : SimpleGraph V} {u w : V}
--|    {motive : {u w : V} → (p : G.Walk u w) → ¬p.Nil → Sort u_1}
--|    (cons :
--|      {u v w : V} →
--|        (h : G.Adj u v) → (q : G.Walk v w) → motive (SimpleGraph.Walk.cons h q) ⋯)
--|    (p : G.Walk u w) (hp : ¬p.Nil) : motive p hp
--|   The recursion principle for nonempty walks
-- total

--| def SimpleGraph.Walk.ofSupport.{u} {V : Type u} {G : SimpleGraph V} (l : List V)
--|    (hne : l ≠ []) (hchain : List.IsChain G.Adj l) : G.Walk (l.head hne) (l.getLast hne)
--|   Construct a walk from a list of vertices where adjacent vertices in the list are also adjacent
--|   in the graph
-- total

--| def SimpleGraph.Walk.ofDarts.{u} {V : Type u} {G : SimpleGraph V} (l : List G.Dart)
--|    (hne : l ≠ []) (hchain : List.IsChain G.DartAdj l) :
--|    G.Walk (l.head hne).toProd.1 (l.getLast hne).toProd.2
--|   Construct a walk from a list of darts where adjacent darts in the list are also adjacent in
--|   the graph
-- total

/-! ## Tags of operations not declared in this module -/
