module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Clique
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.averageDegree.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α)
--|    [DecidableRel G.Adj] : ℚ
--|   The average degree of `G`.
-- `0 / 0` for the graph without vertices.
declare_well_defined {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] :
  SimpleGraph.averageDegree G if Nonempty α by
  · have := h_wd
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

--| def SimpleGraph.degreeMultiset.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α)
--|    [DecidableRel G.Adj] : Multiset ℕ
--|   The multiset of degrees of a graph.
-- total

--| def SimpleGraph.degreeSequence.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α)
--|    [DecidableRel G.Adj] : List ℕ
--|   The degree sequence of a graph, sorted in nondecreasing order.
-- total

--| def SimpleGraph.degreeSequenceMultiplicity.{u_1} {α : Type u_1} [Fintype α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ
--|   The maximum number of occurrences of any term of the degree sequence of `G`.
-- `0` without vertices is the supremum of no multiplicities in `ℕ` (as `maxDegree`).
-- total

--| def SimpleGraph.edegree.{u_2} {V : Type u_2} (G : SimpleGraph V) (v : V) : ℕ∞
--|   Infinite graphs: definitions for max degree and clique number so that the maximum degree of a
--|   graph with unbounded degree is `∞` rather than 0.
-- total

--| def SimpleGraph.emaxDegree.{u_2} {V : Type u_2} (G : SimpleGraph V) : ℕ∞
-- total

--| def SimpleGraph.non_edge_neighborhood_card.{u_1} {α : Type u_1} [Fintype α]
--|    [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] (e : Sym2 α) : ℕ
--|   Cardinality of the union of the neighbourhoods of the ends of the non-edge `e`.
-- total

--| def SimpleGraph.NG.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
--|    [DecidableRel G.Adj] : ℝ
--|   Minimum size of the neighbourhood of a non-edge of `G`.
-- Undocumented fallback `Fintype.card α` for complete graphs, which have no non-edge.
declare_well_defined {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] :
  SimpleGraph.NG G if G ≠ ⊤

--| def SimpleGraph.S.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α) : ℝ
-- No docstring; the value is the second-largest degree (entry `card - 2` of the sorted
-- degrees), with the junk `0` for graphs with fewer than two vertices.
declare_well_defined {α : Type*} [Fintype α] (G : SimpleGraph α) :
  SimpleGraph.S G if 1 < Fintype.card α

--| def SimpleGraph.secondSmallestDegree.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α)
--|    [DecidableRel G.Adj] : ℕ
--|   The **second-smallest degree** of `G`'s degree sequence — DeLaVina's `σ(G)` per the WOWII
--|   definitions popup (defEntry 65): "order the degree sequence in nondecreasing order `d₁ ≤ d₂ ≤
--|   … ≤ dₙ`, the second smallest degree of the sequence is the 2nd entry". For graphs with `n ≤ 1`
--|   we conventionally return `0`.
-- Questionable: `0` for graphs with at most one vertex is documented
-- ("conventionally"), but such graphs have no second-smallest degree.
declare_well_defined {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] :
  SimpleGraph.secondSmallestDegree G if 1 < Fintype.card α

--| def SimpleGraph.numTrianglesAtVertex.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) : ℕ
--|   The number of triangles (3-cliques) of `G` incident to vertex `v`: the number of 3-element
--|   cliques containing `v`.
-- total

--| def SimpleGraph.degreeL2Norm.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α)
--|    [DecidableRel G.Adj] : ℝ
--|   The length of a graph: the square root of the sum of the squares of degrees.
-- total

--| def SimpleGraph.countDegreeK.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α)
--|    [DecidableRel G.Adj] (k : ℕ) : ℕ
--|   The number of vertices of degree k in `G`.
-- total

/-! ## Tags of operations not declared in this module -/
