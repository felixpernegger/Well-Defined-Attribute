module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import all Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Clique
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex`

Mirror of `Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev SimpleGraph.Coloring.{u, v} {V : Type u} (G : SimpleGraph V) (α : Type v) :
--|    Type (max u v)
--|   An `α`-coloring of a simple graph `G` is a homomorphism of `G` into the complete graph on `α`.
--|   This is also known as a proper coloring.
-- total

--| def SimpleGraph.Coloring.mk.{u, u_2} {V : Type u} {G : SimpleGraph V} {α : Type u_2}
--|    (color : V → α) (valid : ∀ {v w : V}, G.Adj v w → color v ≠ color w) : G.Coloring α
--|   Construct a term of `SimpleGraph.Coloring` using a function that assigns vertices to colors
--|   and a proof that it is as proper coloring.
--|
--|   (Note: this is a definitionally the constructor for `SimpleGraph.Hom`, but with a
--|   syntactically better proper coloring hypothesis.)
-- total

--| def SimpleGraph.Coloring.colorClass.{u, u_2} {V : Type u} {G : SimpleGraph V}
--|    {α : Type u_2} (C : G.Coloring α) (c : α) : Set V
--|   The color class of a given color.
-- total

--| def SimpleGraph.Coloring.colorClasses.{u, u_2} {V : Type u} {G : SimpleGraph V}
--|    {α : Type u_2} (C : G.Coloring α) : Set (Set V)
--|   The set containing all color classes.
-- total

--| abbrev SimpleGraph.Coloring.comap.{u, u_4, u_5} {V : Type u} {G : SimpleGraph V}
--|    {V' : Type u_4} {G' : SimpleGraph V'} {α : Type u_5} (C : G'.Coloring α)
--|    (f : G →g G') : G.Coloring α
--|   Coloring induced from a homomorphism to a colored graph.
-- total

--| instance SimpleGraph.instFintypeColoring.{u, u_2} {V : Type u} {G : SimpleGraph V}
--|    {α : Type u_2} [Fintype V] [Fintype α] : Fintype (G.Coloring α)

--| def SimpleGraph.Colorable.{u} {V : Type u} (G : SimpleGraph V) (n : ℕ) : Prop
--|   Whether a graph can be colored by at most `n` colors.
-- total

--| def SimpleGraph.Coloring.ofIsEmpty.{u, u_2} {V : Type u} {G : SimpleGraph V}
--|    {α : Type u_2} [IsEmpty V] : G.Coloring α
--|   The coloring of an empty graph.
-- total

--| abbrev SimpleGraph.Coloring.homMap.{u, u_4} {V : Type u} {G : SimpleGraph V} {α : Type u_4}
--|    (f : G.Coloring α) : G →g SimpleGraph.map (⇑f) G
--|   A coloring of a graph `G` is a homomorphism from it to the mapped graph. This is `Hom.map`
--|   spelled using colorings. The mapped graph `G.map f` can be thought of as taking the original
--|   graph `G` and considering every color class (independent set) as a single vertex.
-- total

--| def SimpleGraph.selfColoring.{u} {V : Type u} (G : SimpleGraph V) : G.Coloring V
--|   The "tautological" coloring of a graph, using the vertices of the graph as colors.
-- total

--| def SimpleGraph.chromaticNumber.{u} {V : Type u} (G : SimpleGraph V) : ℕ∞
--|   The chromatic number of a graph is the minimal number of colors needed to color it. This is
--|   `⊤` (infinity) iff `G` isn't colorable with finitely many colors.
--|
--|   If `G` is colorable, then `ENat.toNat G.chromaticNumber` is the `ℕ`-valued chromatic number.
-- `⊤` iff no finite coloring exists, as documented: an honest value in `ℕ∞`.
-- total

--| def SimpleGraph.recolorOfEmbedding.{u, u_4, u_5} {V : Type u} (G : SimpleGraph V)
--|    {α : Type u_4} {β : Type u_5} (f : α ↪ β) : G.Coloring α ↪ G.Coloring β
--|   Given an embedding, there is an induced embedding of colorings.
-- total

--| def SimpleGraph.recolorOfEquiv.{u, u_4, u_5} {V : Type u} (G : SimpleGraph V)
--|    {α : Type u_4} {β : Type u_5} (f : α ≃ β) : G.Coloring α ≃ G.Coloring β
--|   Given an equivalence, there is an induced equivalence between colorings.
-- total

--| def SimpleGraph.recolorOfCardLE.{u, u_4, u_5} {V : Type u} (G : SimpleGraph V)
--|    {α : Type u_4} {β : Type u_5} [Fintype α] [Fintype β]
--|    (hn : Fintype.card α ≤ Fintype.card β) : G.Coloring α ↪ G.Coloring β
--|   There is a noncomputable embedding of `α`-colorings to `β`-colorings if `β` has at least as
--|   large a cardinality as `α`.
-- total

--| def SimpleGraph.Colorable.toColoring.{u, u_2} {V : Type u} {G : SimpleGraph V}
--|    {α : Type u_2} [Fintype α] {n : ℕ} (hc : G.Colorable n) (hn : n ≤ Fintype.card α) :
--|    G.Coloring α
--|   Noncomputably get a coloring from colorability.
-- total

--| def SimpleGraph.CompleteBipartiteGraph.bicoloring.{u_4, u_5} (V : Type u_4)
--|    (W : Type u_5) : (completeBipartiteGraph V W).Coloring Bool
--|   The bicoloring of a complete bipartite graph using whether a vertex is on the left or on the
--|   right.
-- total

--| def SimpleGraph.completeMultipartiteGraph.coloring.{u_4, u_5} {ι : Type u_4}
--|    (V : ι → Type u_5) : (SimpleGraph.completeMultipartiteGraph V).Coloring ι
--|   The canonical `ι`-coloring of a `completeMultipartiteGraph` with parts indexed by `ι`
-- total

--| def SimpleGraph.coloringCongr.{u, u_2, u_3, u_4} {V : Type u} {G : SimpleGraph V}
--|    {α : Type u_2} {β : Type u_3} {W : Type u_4} {H : SimpleGraph W} (f : G ≃g H)
--|    (g : α ≃ β) : G.Coloring α ≃ H.Coloring β
--|   Equivalence of colorings induced by isomorphisms of graphs and equivalence of colors.
-- total

/-! ## Tags of operations not declared in this module -/
