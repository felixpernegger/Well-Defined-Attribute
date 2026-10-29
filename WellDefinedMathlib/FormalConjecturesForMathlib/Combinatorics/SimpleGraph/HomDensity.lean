import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.HomDensity
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Algebra.Equiv
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Expect
import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Maps
import WellDefinedMathlib.Mathlib.Data.EReal.Basic
import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic
import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlib.Mathlib.LinearAlgebra.Span.Defs
import WellDefinedMathlib.Mathlib.Order.Filter.Cofinite
import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.HomDensity`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.HomDensity` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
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
  SimpleGraph.homDensity H G if Nonempty V → Nonempty W by
  · rcases isEmpty_or_nonempty V with hV | hV
    · simp [Fintype.card_eq_zero]
    · have := h_wd hV
      exact pow_ne_zero _ (by exact_mod_cast (Fintype.card_pos (α := W)).ne')

/-! ## Tags of operations not declared in this module -/
