module

public import Mathlib.Combinatorics.SimpleGraph.Maps
import all Mathlib.Combinatorics.SimpleGraph.Maps
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Basic
public import WellDefinedMathlib.Mathlib.Data.Finset.Lattice.Fold

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Maps`

Mirror of `Mathlib.Combinatorics.SimpleGraph.Maps` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Combinatorics.SimpleGraph.Maps`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.map.{u_1, u_2} {V : Type u_1} {W : Type u_2} (f : V → W)
--|    (G : SimpleGraph V) : SimpleGraph W
--|   Given a function, there is a covariant induced map on graphs by pushing forward the adjacency
--|   relation.
--|
--|   This is injective when the function is (see `SimpleGraph.map_injective`).
-- total

--| def SimpleGraph.comap.{u_1, u_2} {V : Type u_1} {W : Type u_2} (f : V → W)
--|    (G : SimpleGraph W) : SimpleGraph V
--|   Given a function, there is a contravariant induced map on graphs by pulling back the adjacency
--|   relation. This is one of the ways of creating induced graphs. See `SimpleGraph.induce` for a
--|   wrapper.
--|
--|   This is surjective when `f` is injective (see `SimpleGraph.comap_surjective`).
-- total

--| abbrev SimpleGraph.completeMultipartiteGraph.{u_5, u_6} {ι : Type u_5} (V : ι → Type u_6) :
--|    SimpleGraph ((i : ι) × V i)
--|   Given a family of vertex types indexed by `ι`, pulling back from `⊤ : SimpleGraph ι` yields
--|   the complete multipartite graph on the family. Two vertices are adjacent if and only if their
--|   indices are not equal.
-- total

--| def Equiv.simpleGraph.{u_1, u_2} {V : Type u_1} {W : Type u_2} (e : V ≃ W) :
--|    SimpleGraph V ≃ SimpleGraph W
--|   Equivalent types have equivalent simple graphs.
-- total

--| abbrev SimpleGraph.induce.{u_1} {V : Type u_1} (s : Set V) (G : SimpleGraph V) :
--|    SimpleGraph ↑s
--|   Restrict a graph to the vertices in the set `s`, deleting all edges incident to vertices
--|   outside the set. This is a wrapper around `SimpleGraph.comap`.
-- total

--| abbrev SimpleGraph.spanningCoe.{u_1} {V : Type u_1} {s : Set V} (G : SimpleGraph ↑s) :
--|    SimpleGraph V
--|   Given a graph on a set of vertices, we can make it be a `SimpleGraph V` by adding in the
--|   remaining vertices without adding in any additional edges. This is a wrapper around
--|   `SimpleGraph.map`.
-- total

--| abbrev SimpleGraph.Hom.{u_1, u_2} {V : Type u_1} {W : Type u_2} (G : SimpleGraph V)
--|    (G' : SimpleGraph W) : Type (max u_1 u_2)
--|   A graph homomorphism is a map on vertex sets that respects adjacency relations.
--|
--|   The notation `G →g G'` represents the type of graph homomorphisms.
-- total

--| abbrev SimpleGraph.Embedding.{u_1, u_2} {V : Type u_1} {W : Type u_2} (G : SimpleGraph V)
--|    (G' : SimpleGraph W) : Type (max u_1 u_2)
--|   A graph embedding is an embedding `f` such that for vertices `v w : V`, `G'.Adj (f v) (f w) ↔
--|   G.Adj v w`. Its image is an induced subgraph of G'.
--|
--|   The notation `G ↪g G'` represents the type of graph embeddings.
-- total

--| abbrev SimpleGraph.Iso.{u_1, u_2} {V : Type u_1} {W : Type u_2} (G : SimpleGraph V)
--|    (G' : SimpleGraph W) : Type (max u_1 u_2)
--|   A graph isomorphism is a bijective map on vertex sets that respects adjacency relations.
--|
--|   The notation `G ≃g G'` represents the type of graph isomorphisms.
-- total

--| abbrev SimpleGraph.HomClass.{u_1, u_2, u_5} {V : Type u_1} {W : Type u_2} (F : Type u_5)
--|    (G : SimpleGraph V) (H : SimpleGraph W) [FunLike F V W] : Prop
--|   `HomClass F G H` asserts that `F` is a type of adjacency-preserving morphism.
-- total

--| abbrev SimpleGraph.Hom.id.{u_1} {V : Type u_1} {G : SimpleGraph V} : G →g G
--|   The identity homomorphism from a graph to itself.
-- total

--| instance SimpleGraph.Hom.instUniqueOfIsEmpty.{u_1, u_2} {V : Type u_1} {W : Type u_2}
--|    {G : SimpleGraph V} {H : SimpleGraph W} [IsEmpty V] : Unique (G →g H)

--| def SimpleGraph.Hom.mapEdgeSet.{u_1, u_2} {V : Type u_1} {W : Type u_2}
--|    {G : SimpleGraph V} {G' : SimpleGraph W} (f : G →g G') (e : ↑G.edgeSet) :
--|    ↑G'.edgeSet
--|   The map between edge sets induced by a homomorphism. The underlying map on edges is given by
--|   `Sym2.map`.
-- total

--| def SimpleGraph.Hom.mapNeighborSet.{u_1, u_2} {V : Type u_1} {W : Type u_2}
--|    {G : SimpleGraph V} {G' : SimpleGraph W} (f : G →g G') (v : V)
--|    (w : ↑(G.neighborSet v)) : ↑(G'.neighborSet (f v))
--|   The map between neighbor sets induced by a homomorphism.
-- total

--| def SimpleGraph.Hom.mapDart.{u_1, u_2} {V : Type u_1} {W : Type u_2} {G : SimpleGraph V}
--|    {G' : SimpleGraph W} (f : G →g G') (d : G.Dart) : G'.Dart
--|   The map between darts induced by a homomorphism.
-- total

--| def SimpleGraph.Hom.ofLE.{u_1} {V : Type u_1} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
--|    G₁ →g G₂
--|   The graph homomorphism from a smaller graph to a bigger one.
-- total

--| def SimpleGraph.Hom.map.{u_1, u_2} {V : Type u_1} {W : Type u_2} (f : V → W)
--|    (G : SimpleGraph V) (h : ∀ {u v : V}, G.Adj u v → f u ≠ f v) :
--|    G →g SimpleGraph.map f G
--|   A function `f` that is injective on adjacent vertices in a graph `G` (equivalently `f` is a
--|   valid `W`-coloring of `G`, or `G ≤ comap ⊤ f`) is a homomorphism from `G` to the mapped graph.
-- total

--| def SimpleGraph.Hom.comap.{u_1, u_2} {V : Type u_1} {W : Type u_2} (f : V → W)
--|    (G : SimpleGraph W) : SimpleGraph.comap f G →g G
--|   There is a homomorphism to a graph from a comapped graph. When the function is injective, this
--|   is an embedding (see `SimpleGraph.Embedding.comap`).
-- total

--| abbrev SimpleGraph.Hom.comp.{u_1, u_2, u_3} {V : Type u_1} {W : Type u_2} {X : Type u_3}
--|    {G : SimpleGraph V} {G' : SimpleGraph W} {G'' : SimpleGraph X} (f' : G' →g G'')
--|    (f : G →g G') : G →g G''
--|   Composition of graph homomorphisms.
-- total

--| abbrev SimpleGraph.Embedding.refl.{u_1} {V : Type u_1} {G : SimpleGraph V} : G ↪g G
--|   The identity embedding from a graph to itself.
-- total

--| abbrev SimpleGraph.Embedding.toHom.{u_1, u_2} {V : Type u_1} {W : Type u_2}
--|    {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ↪g G') : G →g G'
--|   An embedding of graphs gives rise to a homomorphism of graphs.
-- total

--| def SimpleGraph.Embedding.mapEdgeSet.{u_1, u_2} {V : Type u_1} {W : Type u_2}
--|    {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ↪g G') : ↑G.edgeSet ↪ ↑G'.edgeSet
--|   A graph embedding induces an embedding of edge sets.
-- total

--| def SimpleGraph.Embedding.mapNeighborSet.{u_1, u_2} {V : Type u_1} {W : Type u_2}
--|    {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ↪g G') (v : V) :
--|    ↑(G.neighborSet v) ↪ ↑(G'.neighborSet (f v))
--|   A graph embedding induces an embedding of neighbor sets.
-- total

--| def SimpleGraph.Embedding.isoInduceRange.{u_1, u_2} {V : Type u_1} {W : Type u_2}
--|    {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ↪g G') :
--|    G ≃g SimpleGraph.induce (Set.range ⇑f) G'
--|   A graph embedding induces a graph isomorphism between its domain and its range
-- total

--| def SimpleGraph.Embedding.comap.{u_1, u_2} {V : Type u_1} {W : Type u_2} (f : V ↪ W)
--|    (G : SimpleGraph W) : SimpleGraph.comap (⇑f) G ↪g G
--|   Given an injective function, there is an embedding from the comapped graph into the original
--|   graph.
-- total

--| def SimpleGraph.Embedding.map.{u_1, u_2} {V : Type u_1} {W : Type u_2} (f : V ↪ W)
--|    (G : SimpleGraph V) : G ↪g SimpleGraph.map (⇑f) G
--|   Given an injective function, there is an embedding from a graph into the mapped graph.
-- total

--| abbrev SimpleGraph.Embedding.induce.{u_1} {V : Type u_1} {G : SimpleGraph V} (s : Set V) :
--|    SimpleGraph.induce s G ↪g G
--|   Induced graphs embed in the original graph.
--|
--|   Note that if `G.induce s = ⊤` (i.e., if `s` is a clique) then this gives the embedding of a
--|   complete graph.
-- total

--| abbrev SimpleGraph.Embedding.spanningCoe.{u_1} {V : Type u_1} {s : Set V}
--|    (G : SimpleGraph ↑s) : G ↪g G.spanningCoe
--|   Graphs on a set of vertices embed in their `spanningCoe`.
-- total

--| def SimpleGraph.Embedding.completeGraph.{u_5, u_6} {α : Type u_5} {β : Type u_6}
--|    (f : α ↪ β) : SimpleGraph.completeGraph α ↪g SimpleGraph.completeGraph β
--|   Embeddings of types induce embeddings of complete graphs on those types.
-- total

--| abbrev SimpleGraph.Embedding.comp.{u_1, u_2, u_3} {V : Type u_1} {W : Type u_2}
--|    {X : Type u_3} {G : SimpleGraph V} {G' : SimpleGraph W} {G'' : SimpleGraph X}
--|    (f' : G' ↪g G'') (f : G ↪g G') : G ↪g G''
--|   Composition of graph embeddings.
-- total

--| def SimpleGraph.Embedding.complEquiv.{u_1, u_2} {V : Type u_1} {W : Type u_2}
--|    {G : SimpleGraph V} {H : SimpleGraph W} : G ↪g H ≃ Gᶜ ↪g Hᶜ
--|   Graph embeddings from `G` to `H` are the same thing as graph embeddings from `Gᶜ` to `Hᶜ`.
-- total

--| def SimpleGraph.induceHom.{u_1, u_2} {V : Type u_1} {W : Type u_2} {G : SimpleGraph V}
--|    {G' : SimpleGraph W} {s : Set V} {t : Set W} (φ : G →g G')
--|    (φst : Set.MapsTo (⇑φ) s t) : SimpleGraph.induce s G →g SimpleGraph.induce t G'
--|   The restriction of a morphism of graphs to induced subgraphs.
-- total

--| def SimpleGraph.induceHomOfLE.{u_1} {V : Type u_1} (G : SimpleGraph V) {s s' : Set V}
--|    (h : s ⊆ s') : SimpleGraph.induce s G ↪g SimpleGraph.induce s' G
--|   Given an inclusion of vertex subsets, the induced embedding on induced graphs. This is not an
--|   abbreviation for `induceHom` since we get an embedding in this case.
-- total

--| abbrev SimpleGraph.Iso.refl.{u_1} {V : Type u_1} {G : SimpleGraph V} : G ≃g G
--|   The identity isomorphism of a graph with itself.
-- total

--| abbrev SimpleGraph.Iso.toEmbedding.{u_1, u_2} {V : Type u_1} {W : Type u_2}
--|    {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G') : G ↪g G'
--|   An isomorphism of graphs gives rise to an embedding of graphs.
-- total

--| abbrev SimpleGraph.Iso.toHom.{u_1, u_2} {V : Type u_1} {W : Type u_2} {G : SimpleGraph V}
--|    {G' : SimpleGraph W} (f : G ≃g G') : G →g G'
--|   An isomorphism of graphs gives rise to a homomorphism of graphs.
-- total

--| abbrev SimpleGraph.Iso.symm.{u_1, u_2} {V : Type u_1} {W : Type u_2} {G : SimpleGraph V}
--|    {G' : SimpleGraph W} (f : G ≃g G') : G' ≃g G
--|   The inverse of a graph isomorphism.
-- total

--| def SimpleGraph.Iso.mapEdgeSet.{u_1, u_2} {V : Type u_1} {W : Type u_2}
--|    {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G') : ↑G.edgeSet ≃ ↑G'.edgeSet
--|   An isomorphism of graphs induces an equivalence of edge sets.
-- total

--| def SimpleGraph.Iso.mapNeighborSet.{u_1, u_2} {V : Type u_1} {W : Type u_2}
--|    {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G') (v : V) :
--|    ↑(G.neighborSet v) ≃ ↑(G'.neighborSet (f v))
--|   A graph isomorphism induces an equivalence of neighbor sets.
-- total

--| def SimpleGraph.Iso.comap.{u_1, u_2} {V : Type u_1} {W : Type u_2} (f : V ≃ W)
--|    (G : SimpleGraph W) : SimpleGraph.comap (⇑f) G ≃g G
--|   Given a bijection, there is an embedding from the comapped graph into the original graph.
-- total

--| def SimpleGraph.Iso.map.{u_1, u_2} {V : Type u_1} {W : Type u_2} (f : V ≃ W)
--|    (G : SimpleGraph V) : G ≃g SimpleGraph.map (⇑f) G
--|   Given a bijective function, there is an isomorphism from a graph into the mapped graph.
-- total

--| def SimpleGraph.Iso.completeGraph.{u_5, u_6} {α : Type u_5} {β : Type u_6} (f : α ≃ β) :
--|    SimpleGraph.completeGraph α ≃g SimpleGraph.completeGraph β
--|   Equivalences of types induce isomorphisms of complete graphs on those types.
-- total

--| abbrev SimpleGraph.Iso.homCongr.{u_1, u_2, u_3, u_4} {V : Type u_1} {W : Type u_2}
--|    {X : Type u_3} {Y : Type u_4} {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G')
--|    {G'' : SimpleGraph X} {G''' : SimpleGraph Y} (f' : G'' ≃g G''') :
--|    G →g G'' ≃ G' →g G'''
--|   Equivalence of homomorphisms induced by isomorphisms of graphs.
-- total

--| abbrev SimpleGraph.Iso.comp.{u_1, u_2, u_3} {V : Type u_1} {W : Type u_2} {X : Type u_3}
--|    {G : SimpleGraph V} {G' : SimpleGraph W} {G'' : SimpleGraph X} (f' : G' ≃g G'')
--|    (f : G ≃g G') : G ≃g G''
--|   Composition of graph isomorphisms.
-- total

--| def SimpleGraph.Iso.induce.{u_1, u_2} {V : Type u_1} {W : Type u_2} {G : SimpleGraph V}
--|    {G' : SimpleGraph W} {s : Set V} {t : Set W} (φ : G ≃g G')
--|    (φst : Set.BijOn (⇑φ) s t) : SimpleGraph.induce s G ≃g SimpleGraph.induce t G'
--|   The restriction of an isomorphism of graphs to induced subgraphs.
-- total

--| def SimpleGraph.induceUnivIso.{u_1} {V : Type u_1} (G : SimpleGraph V) :
--|    SimpleGraph.induce Set.univ G ≃g G
--|   The graph induced on `Set.univ` is isomorphic to the original graph.
-- total

--| def SimpleGraph.completeBipartiteGraphCongr.{u_5, u_6, u_7, u_8} {V₁ : Type u_5}
--|    {V₂ : Type u_6} {W₁ : Type u_7} {W₂ : Type u_8} (hV : V₁ ≃ V₂) (hW : W₁ ≃ W₂) :
--|    completeBipartiteGraph V₁ W₁ ≃g completeBipartiteGraph V₂ W₂
--|   The isomorphism between `completeBipartiteGraph V₁ W₁` and `completeBipartiteGraph V₂ W₂`
--|   where `V₁ ≃ V₂` and `W₁ ≃ W₂`.
-- total

--| def SimpleGraph.overFin.{u_1} {V : Type u_1} (G : SimpleGraph V) [Fintype V] {n : ℕ}
--|    (hc : Fintype.card V = n) : SimpleGraph (Fin n)
--|   Given a graph over a finite vertex type `V` and a proof `hc` that `Fintype.card V = n`,
--|   `G.overFin n` is an isomorphic (as shown in `overFinIso`) graph over `Fin n`.
-- total

--| def SimpleGraph.overFinIso.{u_1} {V : Type u_1} (G : SimpleGraph V) [Fintype V] {n : ℕ}
--|    (hc : Fintype.card V = n) : G ≃g G.overFin hc
--|   The isomorphism between `G` and `G.overFin hc`.
-- total

/-! ## Tags of operations not declared in this module -/
