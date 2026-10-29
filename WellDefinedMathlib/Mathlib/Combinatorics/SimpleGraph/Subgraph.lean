module

public import Mathlib.Combinatorics.SimpleGraph.Subgraph
import all Mathlib.Combinatorics.SimpleGraph.Subgraph
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Subgraph`

Mirror of `Mathlib.Combinatorics.SimpleGraph.Subgraph` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Combinatorics.SimpleGraph.Subgraph`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.singletonSubgraph.{u} {V : Type u} (G : SimpleGraph V) (v : V) :
--|    G.Subgraph
--|   The one-vertex subgraph.
-- total

--| def SimpleGraph.subgraphOfAdj.{u} {V : Type u} (G : SimpleGraph V) {v w : V}
--|    (hvw : G.Adj v w) : G.Subgraph
--|   The one-edge subgraph.
-- total

--| def SimpleGraph.Subgraph.coe.{u} {V : Type u} {G : SimpleGraph V} (G' : G.Subgraph) :
--|    SimpleGraph ↑G'.verts
--|   Coercion from `G' : Subgraph G` to a `SimpleGraph G'.verts`.
-- total

--| def SimpleGraph.Subgraph.IsSpanning.{u} {V : Type u} {G : SimpleGraph V}
--|    (G' : G.Subgraph) : Prop
--|   A subgraph is called a *spanning subgraph* if it contains all the vertices of `G`.
-- total

--| def SimpleGraph.Subgraph.spanningCoe.{u} {V : Type u} {G : SimpleGraph V}
--|    (G' : G.Subgraph) : SimpleGraph V
--|   Coercion from `Subgraph G` to `SimpleGraph V`.  If `G'` is a spanning subgraph, then
--|   `G'.spanningCoe` yields an isomorphic graph. In general, this adds in all vertices from `V` as
--|   isolated vertices.
-- total

--| def SimpleGraph.Subgraph.coeEmbeddingSpanningCoe.{u} {V : Type u} {G : SimpleGraph V}
--|    (G' : G.Subgraph) : G'.coe ↪g G'.spanningCoe
--|   `coe` can be embedded in `spanningCoe`.
-- total

--| def SimpleGraph.Subgraph.spanningCoeEquivCoeOfSpanning.{u} {V : Type u}
--|    {G : SimpleGraph V} (G' : G.Subgraph) (h : G'.IsSpanning) : G'.spanningCoe ≃g G'.coe
--|   `spanningCoe` is equivalent to `coe` for a subgraph that `IsSpanning`.
-- total

--| def SimpleGraph.Subgraph.IsInduced.{u} {V : Type u} {G : SimpleGraph V}
--|    (G' : G.Subgraph) : Prop
--|   A subgraph is called an *induced subgraph* if vertices of `G'` are adjacent if they are
--|   adjacent in `G`.
-- total

--| def SimpleGraph.Subgraph.support.{u} {V : Type u} {G : SimpleGraph V} (H : G.Subgraph) :
--|    Set V
--|   `H.support` is the set of vertices that form edges in the subgraph `H`.
-- total

--| def SimpleGraph.Subgraph.neighborSet.{u} {V : Type u} {G : SimpleGraph V}
--|    (G' : G.Subgraph) (v : V) : Set V
--|   `G'.neighborSet v` is the set of vertices adjacent to `v` in `G'`.
-- total

--| def SimpleGraph.Subgraph.coeNeighborSetEquiv.{u} {V : Type u} {G : SimpleGraph V}
--|    {G' : G.Subgraph} (v : ↑G'.verts) : ↑(G'.coe.neighborSet v) ≃ ↑(G'.neighborSet ↑v)
--|   A subgraph as a graph has equivalent neighbor sets.
-- total

--| def SimpleGraph.Subgraph.edgeSet.{u} {V : Type u} {G : SimpleGraph V} (G' : G.Subgraph) :
--|    Set (Sym2 V)
--|   The edge set of `G'` consists of a subset of edges of `G`.
-- total

--| def SimpleGraph.Subgraph.incidenceSet.{u} {V : Type u} {G : SimpleGraph V}
--|    (G' : G.Subgraph) (v : V) : Set (Sym2 V)
--|   The `incidenceSet` is the set of edges incident to a given vertex.
-- total

--| abbrev SimpleGraph.Subgraph.vert.{u} {V : Type u} {G : SimpleGraph V} (G' : G.Subgraph)
--|    (v : V) (h : v ∈ G'.verts) : ↑G'.verts
--|   Give a vertex as an element of the subgraph's vertex type.
-- total

--| def SimpleGraph.Subgraph.copy.{u} {V : Type u} {G : SimpleGraph V} (G' : G.Subgraph)
--|    (V'' : Set V) (hV : V'' = G'.verts) (adj' : V → V → Prop) (hadj : adj' = G'.Adj) :
--|    G.Subgraph
--|   Create an equal copy of a subgraph (see `copy_eq`) with possibly different definitional
--|   equalities. See Note [range copy pattern].
-- total

--| instance SimpleGraph.Subgraph.instMax.{u} {V : Type u} {G : SimpleGraph V} : Max G.Subgraph

--| instance SimpleGraph.Subgraph.instMin.{u} {V : Type u} {G : SimpleGraph V} : Min G.Subgraph

--| instance SimpleGraph.Subgraph.instTop.{u} {V : Type u} {G : SimpleGraph V} : Top G.Subgraph

--| instance SimpleGraph.Subgraph.instBot.{u} {V : Type u} {G : SimpleGraph V} : Bot G.Subgraph

--| instance SimpleGraph.Subgraph.instSupSet.{u} {V : Type u} {G : SimpleGraph V} :
--|    SupSet G.Subgraph

--| instance SimpleGraph.Subgraph.instInfSet.{u} {V : Type u} {G : SimpleGraph V} :
--|    InfSet G.Subgraph

--| def SimpleGraph.Subgraph.topIso.{u} {V : Type u} {G : SimpleGraph V} : ⊤.coe ≃g G
--|   The graph isomorphism between the top element of `G.subgraph` and `G`.
-- total

--| instance SimpleGraph.Subgraph.instPartialOrder.{u} {V : Type u} {G : SimpleGraph V} :
--|    PartialOrder G.Subgraph

--| instance SimpleGraph.Subgraph.distribLattice.{u} {V : Type u} {G : SimpleGraph V} :
--|    DistribLattice G.Subgraph

--| instance SimpleGraph.Subgraph.instBoundedOrder.{u} {V : Type u} {G : SimpleGraph V} :
--|    BoundedOrder G.Subgraph

--| instance SimpleGraph.Subgraph.instCompleteLattice.{u} {V : Type u} {G : SimpleGraph V} :
--|    CompleteLattice G.Subgraph

--| instance SimpleGraph.Subgraph.instCompletelyDistribLattice.{u} {V : Type u}
--|    {G : SimpleGraph V} : CompletelyDistribLattice G.Subgraph

--| def SimpleGraph.toSubgraph.{u} {V : Type u} {G : SimpleGraph V} (H : SimpleGraph V)
--|    (h : H ≤ G) : G.Subgraph
--|   Turn a subgraph of a `SimpleGraph` into a member of its subgraph type.
-- total

--| def SimpleGraph.Subgraph.botIso.{u} {V : Type u} {G : SimpleGraph V} :
--|    ⊥.coe ≃g SimpleGraph.emptyGraph Empty
--|   The bottom of the `Subgraph G` lattice is isomorphic to the empty graph on the empty vertex
--|   type.
-- total

--| def SimpleGraph.Subgraph.map.{u, v} {V : Type u} {W : Type v} {G : SimpleGraph V}
--|    {G' : SimpleGraph W} (f : G →g G') (H : G.Subgraph) : G'.Subgraph
--|   Graph homomorphisms induce a covariant function on subgraphs.
-- total

--| def SimpleGraph.Subgraph.comap.{u, v} {V : Type u} {W : Type v} {G : SimpleGraph V}
--|    {G' : SimpleGraph W} (f : G →g G') (H : G'.Subgraph) : G.Subgraph
--|   Graph homomorphisms induce a contravariant function on subgraphs.
-- total

--| instance SimpleGraph.Subgraph.instFintypeOfDecidableEqOfDecidableRelAdj.{u} {V : Type u}
--|    {G : SimpleGraph V} [DecidableEq V] [Fintype V] [DecidableRel G.Adj] :
--|    Fintype G.Subgraph

--| def SimpleGraph.Subgraph.inclusion.{u} {V : Type u} {G : SimpleGraph V} {x y : G.Subgraph}
--|    (h : x ≤ y) : x.coe →g y.coe
--|   Given two subgraphs, one a subgraph of the other, there is an induced injective homomorphism
--|   of the subgraphs as graphs.
-- total

--| def SimpleGraph.Subgraph.hom.{u} {V : Type u} {G : SimpleGraph V} (x : G.Subgraph) :
--|    x.coe →g G
--|   There is an induced injective homomorphism of a subgraph of `G` into `G`.
-- total

--| def SimpleGraph.Subgraph.spanningHom.{u} {V : Type u} {G : SimpleGraph V}
--|    (x : G.Subgraph) : x.spanningCoe →g G
--|   There is an induced injective homomorphism of a subgraph of `G` as a spanning subgraph into
--|   `G`.
-- total

--| instance SimpleGraph.Subgraph.finiteAt.{u} {V : Type u} {G : SimpleGraph V} {G' : G.Subgraph}
--|    (v : ↑G'.verts) [DecidableRel G'.Adj] [Fintype ↑(G.neighborSet ↑v)] :
--|    Fintype ↑(G'.neighborSet ↑v)

--| def SimpleGraph.Subgraph.finiteAtOfSubgraph.{u} {V : Type u} {G : SimpleGraph V}
--|    {G' G'' : G.Subgraph} [DecidableRel G'.Adj] (h : G' ≤ G'') (v : ↑G'.verts)
--|    [Fintype ↑(G''.neighborSet ↑v)] : Fintype ↑(G'.neighborSet ↑v)
--|   If a subgraph is locally finite at a vertex, then so are subgraphs of that subgraph.
--|
--|   This is not an instance because `G''` cannot be inferred.
-- total

--| instance SimpleGraph.Subgraph.instFintypeElemNeighborSetOfVertsOfDecidablePredMemSet.{u}
--|    {V : Type u} {G : SimpleGraph V} (G' : G.Subgraph) [Fintype ↑G'.verts] (v : V)
--|    [DecidablePred fun x ↦ x ∈ G'.neighborSet v] : Fintype ↑(G'.neighborSet v)

--| instance SimpleGraph.Subgraph.coeFiniteAt.{u} {V : Type u} {G : SimpleGraph V}
--|    {G' : G.Subgraph} (v : ↑G'.verts) [Fintype ↑(G'.neighborSet ↑v)] :
--|    Fintype ↑(G'.coe.neighborSet v)

--| def SimpleGraph.Subgraph.degree.{u} {V : Type u} {G : SimpleGraph V} (G' : G.Subgraph)
--|    (v : V) [Fintype ↑(G'.neighborSet v)] : ℕ
--|   The degree of a vertex in a subgraph. It's zero for vertices outside the subgraph.
-- Questionable: `0` for vertices outside the subgraph is documented, but such a
-- vertex has no degree in `G'`.
declare_well_defined {V : Type*} {G : SimpleGraph V} (G' : G.Subgraph) (v : V)
    [Fintype (G'.neighborSet v)] :
  G'.degree v if v ∈ G'.verts

--| def SimpleGraph.Embedding.ofIsInduced.{u} {V : Type u} {G : SimpleGraph V}
--|    (G' : G.Subgraph) (hG' : G'.IsInduced) : G'.coe ↪g G
--|   The canonical embedding of an induced subgraph into the ambient graph. Unlike `Subgraph.hom`,
--|   this is an embedding rather than a homomorphism, since induced subgraphs reflect adjacency.
-- total

--| instance SimpleGraph.instUniqueElemVertsSingletonSubgraph.{u} {V : Type u} {G : SimpleGraph V}
--|    (v : V) : Unique ↑(G.singletonSubgraph v).verts

--| abbrev SimpleGraph.Subgraph.coeSubgraph.{u} {V : Type u} {G : SimpleGraph V}
--|    {G' : G.Subgraph} : G'.coe.Subgraph → G.Subgraph
--|   Given a subgraph of a subgraph of `G`, construct a subgraph of `G`.
-- total

--| abbrev SimpleGraph.Subgraph.restrict.{u} {V : Type u} {G : SimpleGraph V} {G' : G.Subgraph} :
--|    G.Subgraph → G'.coe.Subgraph
--|   Given a subgraph of `G`, restrict it to being a subgraph of another subgraph `G'` by taking
--|   the portion of `G` that intersects `G'`.
-- total

--| def SimpleGraph.Subgraph.deleteEdges.{u} {V : Type u} {G : SimpleGraph V}
--|    (G' : G.Subgraph) (s : Set (Sym2 V)) : G.Subgraph
--|   Given a subgraph `G'` and a set of vertex pairs, remove all of the corresponding edges from
--|   its edge set, if present.
--|
--|   See also: `SimpleGraph.deleteEdges`.
-- total

--| def SimpleGraph.Subgraph.induce.{u} {V : Type u} {G : SimpleGraph V} (G' : G.Subgraph)
--|    (s : Set V) : G.Subgraph
--|   The induced subgraph of a subgraph. The expectation is that `s ⊆ G'.verts` for the usual
--|   notion of an induced subgraph, but, in general, `s` is taken to be the new vertex set and
--|   edges are induced from the subgraph `G'`.
-- Questionable: the docstring documents the value for `s ⊄ G'.verts` instead of
-- calling it junk; tagged as `Matroid.restrict`, since only then is it a subgraph of `G'`.
declare_well_defined {V : Type*} {G : SimpleGraph V} (G' : G.Subgraph) (s : Set V) :
  G'.induce s if s ⊆ G'.verts

--| def SimpleGraph.Subgraph.coeInduceIso.{u} {V : Type u} {G : SimpleGraph V}
--|    {G' : G.Subgraph} (s : Set V) (h : s ⊆ G'.verts) :
--|    (G'.induce s).coe ≃g SimpleGraph.induce {v | ↑v ∈ s} G'.coe
--|   Equivalence between an induced subgraph and its corresponding simple graph.
-- total

--| abbrev SimpleGraph.Subgraph.deleteVerts.{u} {V : Type u} {G : SimpleGraph V}
--|    (G' : G.Subgraph) (s : Set V) : G.Subgraph
--|   Given a subgraph and a set of vertices, delete all the vertices from the subgraph, if present.
--|   Any edges incident to the deleted vertices are deleted as well.
-- total

--| def SimpleGraph.Subgraph.coeDeleteVertsIso.{u} {V : Type u} {G : SimpleGraph V}
--|    {G' : G.Subgraph} (s : Set V) :
--|    (G'.deleteVerts s).coe ≃g SimpleGraph.induce {v | ↑v ∉ s} G'.coe
--|   Equivalence between a subgraph with deleted vertices and its corresponding simple graph.
-- total

/-! ## Tags of operations not declared in this module -/
