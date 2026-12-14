module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Clique
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees`

The tags that can first be stated in `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees`
(see `scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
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

/-! ## Tags of operations not declared in this module -/
