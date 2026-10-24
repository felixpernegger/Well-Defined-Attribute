import Mathlib.Topology.EMetricSpace.Diam
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlib.Mathlib.Basic.ENNReal.Basic
import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlib.Mathlib.Data.Finset.Max
import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs
import WellDefinedMathlib.Mathlib.Order.Interval.Finset.Defs
import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Topology.EMetricSpace.Diam`

Mirror of `Mathlib.Topology.EMetricSpace.Diam` (see `old/scripts/mirror.py`). The imports and the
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
