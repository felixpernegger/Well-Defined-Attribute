module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Cvetkovic
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Cvetkovic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Cvetkovic`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Cvetkovic` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Cvetkovic`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.cvetkovic.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ
--|   Given a simple graph `G` with adjacency matrix `A`, this is the number `n₀ + min n₊ n₋` where:
--|   - `n₀` is the multiplicity of zero as an eigenvalue of `A`
--|   - `n₊` is the number of positive eigenvalues of `A` (counting multiplicities)
--|   - `n₋` is the number of negative eigenvalues of `A` (counting multiplicities)
-- The charpoly is monic and splits over `ℝ` (symmetric matrix).
-- total

/-! ## Tags of operations not declared in this module -/
