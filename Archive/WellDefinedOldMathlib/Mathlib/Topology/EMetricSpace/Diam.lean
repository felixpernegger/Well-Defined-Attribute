import Mathlib.Topology.EMetricSpace.Diam
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedOldMathlib.Mathlib.Basic.ENNReal.Basic
import WellDefinedOldMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedOldMathlib.Mathlib.Order.Filter.Cofinite
import WellDefinedOldMathlib.Mathlib.Order.Interval.Multiset
import WellDefinedOldMathlib.Mathlib.Order.SuccPred.Basic
import WellDefinedOldMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedOldMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Topology.EMetricSpace.Diam`

Mirror of `Mathlib.Topology.EMetricSpace.Diam` (see `Archive/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Topology.EMetricSpace.Diam`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Metric.ediam.{u_2} {X : Type u_2} [EDist X] (s : Set X) : ENNReal
--|   The diameter of a set in a pseudoemetric space as an extended nonnegative real number.
-- `∞` for unbounded sets: an honest value in `ℝ≥0∞`; `ediam ∅ = 0` is the
-- supremum of nothing.
-- total

/-! ## Tags of operations not declared in this module -/
