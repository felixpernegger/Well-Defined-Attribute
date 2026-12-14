module

public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Subgraph`

The tags that can first be stated in `Mathlib.Combinatorics.SimpleGraph.Subgraph` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.Subgraph.degree.{u} {V : Type u} {G : SimpleGraph V} (G' : G.Subgraph)
--|    (v : V) [Fintype ↑(G'.neighborSet v)] : ℕ
--|   The degree of a vertex in a subgraph. It's zero for vertices outside the subgraph.
-- Questionable: `0` for vertices outside the subgraph is documented, but such a
-- vertex has no degree in `G'`.
declare_well_defined {V : Type*} {G : SimpleGraph V} (G' : G.Subgraph) (v : V)
    [Fintype (G'.neighborSet v)] :
  G'.degree v if v ∈ G'.verts

--| def SimpleGraph.Subgraph.induce.{u} {V : Type u} {G : SimpleGraph V} (G' : G.Subgraph)
--|    (s : Set V) : G.Subgraph
--|   The induced subgraph of a subgraph. The expectation is that `s ⊆ G'.verts` for the usual
--|   notion of an induced subgraph, but, in general, `s` is taken to be the new vertex set and
--|   edges are induced from the subgraph `G'`.
-- Questionable: the docstring documents the value for `s ⊄ G'.verts` instead of
-- calling it junk; tagged as `Matroid.restrict`, since only then is it a subgraph of `G'`.
declare_well_defined {V : Type*} {G : SimpleGraph V} (G' : G.Subgraph) (s : Set V) :
  G'.induce s if s ⊆ G'.verts

/-! ## Tags of operations not declared in this module -/
