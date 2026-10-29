module

public import Mathlib.Combinatorics.SimpleGraph.Basic
import all Mathlib.Combinatorics.SimpleGraph.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Fintype.Card
public import WellDefinedMathlib.Mathlib.Data.Sym.Sym2
public import WellDefinedMathlib.Mathlib.Order.TypeTags

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Basic`

Mirror of `Mathlib.Combinatorics.SimpleGraph.Basic` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Combinatorics.SimpleGraph.Basic`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.mk'.{u} {V : Type u} :
--|    { adj // (∀ (x y : V), adj x y = adj y x) ∧ ∀ (x : V), ¬adj x x = true } ↪
--|      SimpleGraph V
--|   Constructor for simple graphs using a symmetric irreflexive Boolean function.
-- total

--| instance instFintypeSimpleGraphOfDecidableEq.{u} {V : Type u} [Fintype V] [DecidableEq V] :
--|    Fintype (SimpleGraph V)

--| def SimpleGraph.fromRel.{u} {V : Type u} (r : V → V → Prop) : SimpleGraph V
--|   Construct the simple graph induced by the given relation. It symmetrizes the relation and
--|   makes it irreflexive.
-- total

--| def completeBipartiteGraph.{u_1, u_2} (V : Type u_1) (W : Type u_2) : SimpleGraph (V ⊕ W)
--|   Two vertices are adjacent in the complete bipartite graph on two vertex types if and only if
--|   they are not from the same side. Any bipartite graph may be regarded as a subgraph of one of
--|   these.
-- total

--| def SimpleGraph.IsSubgraph.{u} {V : Type u} (x y : SimpleGraph V) : Prop
--|   The relation that one `SimpleGraph` is a subgraph of another. Note that this should be spelled
--|   `≤`.
-- total

--| instance SimpleGraph.instLE.{u} {V : Type u} : LE (SimpleGraph V)

--| instance SimpleGraph.instMax.{u} {V : Type u} : Max (SimpleGraph V)

--| instance SimpleGraph.instMin.{u} {V : Type u} : Min (SimpleGraph V)

--| instance SimpleGraph.instCompl.{u} {V : Type u} : Compl (SimpleGraph V)

--| instance SimpleGraph.sdiff.{u} {V : Type u} : SDiff (SimpleGraph V)

--| instance SimpleGraph.supSet.{u} {V : Type u} : SupSet (SimpleGraph V)

--| instance SimpleGraph.infSet.{u} {V : Type u} : InfSet (SimpleGraph V)

--| instance SimpleGraph.instPartialOrder.{u} {V : Type u} : PartialOrder (SimpleGraph V)

--| instance SimpleGraph.distribLattice.{u} {V : Type u} : DistribLattice (SimpleGraph V)

--| instance SimpleGraph.completeAtomicBooleanAlgebra.{u} {V : Type u} :
--|    CompleteAtomicBooleanAlgebra (SimpleGraph V)

--| abbrev SimpleGraph.completeGraph.{u} (V : Type u) : SimpleGraph V
--|   The complete graph on a type `V` is the simple graph with all pairs of distinct vertices.
-- total

--| abbrev SimpleGraph.emptyGraph.{u} (V : Type u) : SimpleGraph V
--|   The graph with no edges on a given vertex type `V`.
-- total

--| instance SimpleGraph.uniqueOfSubsingleton.{u} {V : Type u} [Subsingleton V] :
--|    Unique (SimpleGraph V)

--| def SimpleGraph.support.{u} {V : Type u} (G : SimpleGraph V) : Set V
--|   `G.support` is the set of vertices that form edges in `G`.
-- total

--| def SimpleGraph.neighborSet.{u} {V : Type u} (G : SimpleGraph V) (v : V) : Set V
--|   `G.neighborSet v` is the set of vertices adjacent to `v` in `G`.
-- total

--| def SimpleGraph.edgeSetEmbedding.{u_2} (V : Type u_2) : SimpleGraph V ↪o Set (Sym2 V)
--|   The edges of G consist of the unordered pairs of vertices related by `G.Adj`. This is the
--|   order embedding; for the edge set of a particular graph, see `SimpleGraph.edgeSet`.
--|
--|   The way `edgeSet` is defined is such that `mem_edgeSet` is proved by `Iff.rfl`. (That is,
--|   `s(v, w) ∈ G.edgeSet` is definitionally equal to `G.Adj v w`.)
-- total

--| abbrev SimpleGraph.edgeSet.{u} {V : Type u} (G : SimpleGraph V) : Set (Sym2 V)
--|   `G.edgeSet` is the edge set for `G`. This is an abbreviation for `edgeSetEmbedding G` that
--|   permits dot notation.
-- total

--| instance SimpleGraph.fintypeEdgeSet.{u} {V : Type u} (G : SimpleGraph V) [Fintype (Sym2 V)]
--|    [DecidableRel G.Adj] : Fintype ↑G.edgeSet

--| instance SimpleGraph.fintypeEdgeSetBot.{u} {V : Type u} : Fintype ↑⊥.edgeSet

--| instance SimpleGraph.fintypeEdgeSetSup.{u} {V : Type u} (G₁ G₂ : SimpleGraph V) [DecidableEq V]
--|    [Fintype ↑G₁.edgeSet] [Fintype ↑G₂.edgeSet] : Fintype ↑(G₁ ⊔ G₂).edgeSet

--| instance SimpleGraph.fintypeEdgeSetInf.{u} {V : Type u} (G₁ G₂ : SimpleGraph V) [DecidableEq V]
--|    [Fintype ↑G₁.edgeSet] [Fintype ↑G₂.edgeSet] : Fintype ↑(G₁ ⊓ G₂).edgeSet

--| instance SimpleGraph.fintypeEdgeSetSdiff.{u} {V : Type u} (G₁ G₂ : SimpleGraph V)
--|    [DecidableEq V] [Fintype ↑G₁.edgeSet] [Fintype ↑G₂.edgeSet] :
--|    Fintype ↑(G₁ \ G₂).edgeSet

--| def SimpleGraph.fromEdgeSet.{u} {V : Type u} (s : Set (Sym2 V)) : SimpleGraph V
--|   `fromEdgeSet` constructs a `SimpleGraph` from a set of edges, without loops.
-- total

--| instance SimpleGraph.instFintypeElemSym2EdgeSetFromEdgeSetOfDecidableEq.{u} {V : Type u}
--|    (s : Set (Sym2 V)) [DecidableEq V] [Fintype ↑s] :
--|    Fintype ↑(SimpleGraph.fromEdgeSet s).edgeSet

--| def SimpleGraph.incidenceSet.{u} {V : Type u} (G : SimpleGraph V) (v : V) : Set (Sym2 V)
--|   Set of edges incident to a given vertex, aka incidence set.
-- total

--| def SimpleGraph.commonNeighbors.{u} {V : Type u} (G : SimpleGraph V) (v w : V) : Set V
--|   The set of common neighbors between two vertices `v` and `w` in a graph `G` is the
--|   intersection of the neighbor sets of `v` and `w`.
-- total

--| def SimpleGraph.otherVertexOfIncident.{u} {V : Type u} (G : SimpleGraph V) [DecidableEq V]
--|    {v : V} {e : Sym2 V} (h : e ∈ G.incidenceSet v) : V
--|   Given an edge incident to a particular vertex, get the other vertex on the edge.
-- total

--| def SimpleGraph.incidenceSetEquivNeighborSet.{u} {V : Type u} (G : SimpleGraph V)
--|    [DecidableEq V] (v : V) : ↑(G.incidenceSet v) ≃ ↑(G.neighborSet v)
--|   There is an equivalence between the set of edges incident to a given vertex and the set of
--|   vertices adjacent to the vertex.
-- total

--| def SimpleGraph.IsCompleteBetween.{u} {V : Type u} (G : SimpleGraph V) (s t : Set V) :
--|    Prop
--|   The condition that the portion of the simple graph `G` _between_ `s` and `t` is complete, that
--|   is, every vertex in `s` is adjacent to every vertex in `t`, and vice versa.
-- total

--| def SimpleGraph.IsIsolated.{u} {V : Type u} (G : SimpleGraph V) (v : V) : Prop
--|   A vertex in a graph is isolated if it's adjacent to no other vertex.
-- total

--| def SimpleGraph.IsUniversal.{u} {V : Type u} (G : SimpleGraph V) (v : V) : Prop
--|   A vertex in a graph is universal if it's adjacent to every other vertex.
-- total

/-! ## Tags of operations not declared in this module -/
