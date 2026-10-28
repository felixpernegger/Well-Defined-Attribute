import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.HomDensity
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Algebra.Equiv
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Expect
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedOldMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedOldMathlib.Mathlib.Combinatorics.SimpleGraph.Maps
import WellDefinedOldMathlib.Mathlib.Data.EReal.Basic
import WellDefinedOldMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedOldMathlib.Mathlib.Data.Finsupp.Basic
import WellDefinedOldMathlib.Mathlib.Dynamics.PeriodicPts.Defs
import WellDefinedOldMathlib.Mathlib.GroupTheory.Coset.Defs
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Span.Defs
import WellDefinedOldMathlib.Mathlib.Order.Filter.Cofinite
import WellDefinedOldMathlib.Mathlib.Order.OrderIsoNat
import WellDefinedOldMathlib.Mathlib.Order.SuccPred.Basic
import WellDefinedOldMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedOldMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.HomDensity`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.HomDensity` (see
`Archive/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.HomDensity`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def SimpleGraph.homCount.{u_1, u_2} {V : Type u_1} {W : Type u_2} [Fintype V] [Fintype W]
--|    [DecidableEq V] [DecidableEq W] (H : SimpleGraph V) (G : SimpleGraph W)
--|    [DecidableRel H.Adj] [DecidableRel G.Adj] : ℕ
--|   The number of graph homomorphisms `H → G`, as a natural number. For finite vertex types this
--|   is just the cardinality of the `Hom` type.
-- total

--| def SimpleGraph.homDensity.{u_1, u_2} {V : Type u_1} {W : Type u_2} [Fintype V]
--|    [Fintype W] [DecidableEq V] [DecidableEq W] (H : SimpleGraph V) (G : SimpleGraph W)
--|    [DecidableRel H.Adj] [DecidableRel G.Adj] : ℝ
--|   The **homomorphism density** `t(H, G)` of a simple graph `H` in a simple graph `G` with finite
--|   vertex sets is `#Hom(H, G) / |V(G)|^{|V(H)|}`.
-- `0 / 0` when `W` is empty and `V` is not; for empty `V` it is the honest `1 / 1`.
declare_well_defined {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj] :
  SimpleGraph.homDensity H G if Nonempty V → Nonempty W

/-! ## Tags of operations not declared in this module -/
