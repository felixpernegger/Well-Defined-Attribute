import Mathlib.Analysis.Real.Sqrt
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Expect
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Finsupp.Basic
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Submonoid.Membership
import WellDefinedOldMathlib.Mathlib.Algebra.Ring.CharZero
import WellDefinedOldMathlib.Mathlib.Data.EReal.Operations
import WellDefinedOldMathlib.Mathlib.GroupTheory.Subgroup.Center
import WellDefinedOldMathlib.Mathlib.Order.OrderIsoNat
import WellDefinedOldMathlib.Mathlib.SetTheory.Cardinal.Finite
import WellDefinedOldMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
import WellDefinedOldMathlib.Mathlib.Topology.MetricSpace.Bounded

/-!
# Well-definedness tags for `Mathlib.Analysis.Real.Sqrt`

Mirror of `Mathlib.Analysis.Real.Sqrt` (see `Archive/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Analysis.Real.Sqrt`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def NNReal.sqrt : NNReal ≃o NNReal
--|   Square root of a nonnegative real number.
-- total

--| def NNReal.sqrtHom : NNReal →*₀ NNReal
--|   `NNReal.sqrt` as a `MonoidWithZeroHom`.
-- total

--| def Real.sqrt (x : ℝ) : ℝ
--|   The square root of a real number. This returns 0 for negative inputs.
--|
--|   This has notation `√x`. Note that `√x⁻¹` is parsed as `√(x⁻¹)`.
declare_well_defined (x : ℝ) : Real.sqrt x if 0 ≤ x

/-! ## Tags of operations not declared in this module -/
