module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SizeRamsey
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SizeRamsey
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Subgraph
public import WellDefinedMathlib.Mathlib.Order.Interval.Multiset

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SizeRamsey`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SizeRamsey` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SizeRamsey`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.sizeRamsey.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Fintype α]
--|    [Fintype β] (G : SimpleGraph α) (H : SimpleGraph β) : ℕ
--|   The size Ramsey number `r̂(G, H)` is the minimum number of edges in a graph `F` such that any
--|   2-coloring of `F`'s edges contains a copy of `G` in one color or `H` in the other.
--|
--|   A 2-coloring is represented by a subgraph `R ≤ F` (the "red" edges); the "blue" edges are `F \
--|   R`.
-- `sInf` of a nonempty set of `ℕ`: a complete graph on `graphRamsey G H` vertices is an
-- admissible `F`.
-- total

/-! ## Tags of operations not declared in this module -/
