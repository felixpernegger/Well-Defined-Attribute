import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import WellDefinedMathlib.Core
import WellDefinedMathlib.FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Clique
import WellDefinedMathlib.Mathlib.Algebra.Notation.Indicator
import WellDefinedMathlib.Mathlib.Algebra.Order.Round
import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import WellDefinedMathlib.Mathlib.Data.PNat.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Coloring.Vertex`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Coloring.Vertex` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Coloring.Vertex`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def SimpleGraph.IsCriticalEdges.{u_1} {V : Type u_1} (G : SimpleGraph V)
--|    (edges : Set (Sym2 V)) : Prop
--|   A set of edges is critical if deleting them reduces the chromatic number.
-- total

--| def SimpleGraph.IsCriticalEdge.{u_1} {V : Type u_1} (G : SimpleGraph V) (e : Sym2 V) :
--|    Prop
--|   An edge is critical if deleting it reduces the chromatic number.
-- total

--| def SimpleGraph.Subgraph.IsCriticalVerts.{u_1} {V : Type u_1} {G : SimpleGraph V}
--|    (verts : Set V) (G' : G.Subgraph) : Prop
--|   A set of vertices is critical if deleting them reduces the chromatic number.
-- total

--| def SimpleGraph.Subgraph.IsCriticalVertex.{u_1} {V : Type u_1} {G : SimpleGraph V} (v : V)
--|    (G' : G.Subgraph) : Prop
--|   A vertex is critical if deleting it reduces the chromatic number.
-- total

--| def SimpleGraph.IsCritical.{u_1} {V : Type u_1} (G : SimpleGraph V) (k : ℕ) : Prop
--|   A graph `G` is `k`-critical (or vertex-critical) if its chromatic number is `k`, and deleting
--|   any single vertex reduces the chromatic number.
-- total

--| def SimpleGraph.Cocolorable.{u_1} {V : Type u_1} (G : SimpleGraph V) (n : ℕ) : Prop
--|   `G.Cocolorable n` means that the vertices of `G` can be colored with `n` colors so that each
--|   color class induces either an independent set or a complete graph.
-- total

--| def SimpleGraph.cochromaticNumber.{u_1} {V : Type u_1} (G : SimpleGraph V) : ℕ∞
--|   The cochromatic number of a graph is the minimal number of colors needed to color its vertices
--|   so that each color class induces either an independent set or a complete graph. This is `⊤`
--|   (infinity) iff `G` isn't cocolorable with finitely many colors.
--|
--|   If `G` is cocolorable, then `ENat.toNat G.cochromaticNumber` is the `ℕ`-valued cochromatic
--|   number.
-- `⨅` in `ℕ∞`: `⊤` if not finitely cocolorable, as documented.
-- total

--| def SimpleGraph.chromaticCardinal.{u} {V : Type u} (G : SimpleGraph V) : Cardinal.{u}
--|   The chromatic cardinal is the minimal number of colors need to color it. In contrast to
--|   `chromaticNumber`, which assigns `⊤ : ℕ∞` to all non-finitely colorable graphs, this
--|   definition returns a `Cardinal` and can therefore distinguish between different infinite
--|   chromatic numbers.
-- `sInf` of a nonempty set of cardinals (`V` itself colours `G`).
-- total

--| def SimpleGraph.indepNumK.{u_1} {V : Type u_1} (G : SimpleGraph V) (k : ℕ) : ℕ
--|   The maximum size of the union of k finite independent sets.
-- `sSup` in `ℕ`: `0` if `G` has arbitrarily large independent sets and `k ≠ 0` (then the
-- sizes of unions are unbounded). If independent sets are bounded, they are all finite and the
-- `sSup` is the honest maximum.
-- trusted: hard, needs finiteness and a uniform bound for independent sets from `BddAbove` of the
-- sizes of independent sets
declare_well_defined trusted {V : Type*} (G : SimpleGraph V) (k : ℕ) :
  G.indepNumK k if k ≠ 0 → BddAbove {n | ∃ s, G.IsNIndepSet n s}

--| def SimpleGraph.CDSColorable.{u_2} {α : Type u_2} [Fintype α] (G : SimpleGraph α) : Prop
--|   A finite graph is CDS-colorable if it has a proper coloring by natural numbers such that for
--|   all `k > 0`, the number of vertices with color `< k` equals the maximum size of the union of
--|   `k` independent sets.
-- total

--| def SimpleGraph.IsRainbow.{u_4, u_5, u_6} {α : Type u_4} {V : Type u_5} {K : Type u_6}
--|    {H : SimpleGraph α} {G : SimpleGraph V} (f : H →g G) (c : G.EdgeLabeling K) : Prop
--|   A homomorphism `f : H →g G` is rainbow for an edge labeling `c` of `G` if it maps distinct
--|   edges of `H` to edges of `G` with distinct labels.
-- total

--| def SimpleGraph.antiRamseyNum.{u_4} {α : Type u_4} [Fintype α] (H : SimpleGraph α)
--|    (n : ℕ) : ℕ
--|   The anti-Ramsey number $\mathrm{AR}(n, H)$: the maximum number of colors in an edge coloring
--|   of $K_n$ (that is, a labeling of the edges of $K_n$ using every color) that contains no
--|   rainbow copy of $H$, i.e. no injective homomorphism (copy) of $H$ whose edges all receive
--|   different colors.
-- `sSup` in `ℕ` (bounded by the number of edges of `K_n`): the set of admissible colour counts
-- is empty, giving the junk `0`, exactly when `H` has at most one edge and fits into `K_n`
-- (then every copy of `H` is rainbow).
-- trusted: hard, the obligations lose the `Fintype α` instance (`H.edgeSet.Finite`) and need a
-- rainbow-free edge colouring to exist and be bounded
declare_well_defined trusted {α : Type*} [Fintype α] (H : SimpleGraph α) (n : ℕ) :
  H.antiRamseyNum n if 1 < H.edgeSet.ncard ∨ n < Fintype.card α

/-! ## Tags of operations not declared in this module -/
