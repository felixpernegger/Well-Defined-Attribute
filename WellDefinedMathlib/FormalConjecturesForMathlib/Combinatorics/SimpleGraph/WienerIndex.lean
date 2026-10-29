import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WienerIndex
import WellDefinedMathlib.Core
import WellDefinedMathlib.FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WienerIndex`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WienerIndex` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WienerIndex`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def SimpleGraph.wienerIndex.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α) : ℕ
--|   The Wiener index of `G`, which is the sum of distances between all pairs of vertices.
-- Sums `SimpleGraph.dist`, which is the junk `0` for unreachable pairs.
declare_well_defined {α : Type*} [Fintype α] (G : SimpleGraph α) :
  SimpleGraph.wienerIndex G if G.Preconnected by
  · intro x _ u v
    exact h_wd u v

--| def SimpleGraph.computable_wiener.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ
--|   Computable Wiener index: half the sum of all ordered pairwise distances.
-- Sums `computable_dist` (`= SimpleGraph.dist`), which is the junk `0` for unreachable
-- pairs.
-- trusted: hard, needs that a symmetric sum with zero diagonal is even (`2 ∣ ∑ u, ∑ v, dist u v`)
declare_well_defined trusted {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] :
  SimpleGraph.computable_wiener G if G.Preconnected

/-! ## Tags of operations not declared in this module -/
