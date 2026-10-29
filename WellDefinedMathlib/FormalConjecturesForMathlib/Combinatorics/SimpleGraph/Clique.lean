module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Clique
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Clique
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Clique
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Clique`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Clique` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Clique`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.ecliqueNum {V : Type} (G : SimpleGraph V) : ℕ∞
--|   Infinite graphs: definitions for clique number so that the clique number of a graph with
--|   unbounded clique size is `∞` rather than 0.
-- `⨆` in `ℕ∞`: `⊤` for unbounded clique sizes, as documented.
-- total

--| def SimpleGraph.cliqueSizes {V : Type} (G : SimpleGraph V) : Set ℕ
--|   The set of sizes of the cliques (maximal complete subgraphs) of `G`.
-- total

--| def SimpleGraph.trianglesContaining.{u_2} {α : Type u_2} [Fintype α] (G : SimpleGraph α)
--|    (uv : Sym2 α) : Finset (Finset α)
--|   The triangles of `G` containing the edge `uv`, that is, the `3`-cliques of `G` whose vertex
--|   set contains both endpoints of `uv`.
-- The docstring defines the value for every `uv` ("contains both endpoints"), so a
-- non-edge or diagonal `uv` is not junk.
-- total

/-! ## Tags of operations not declared in this module -/
