import Mathlib.Topology.EMetricSpace.Diam
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlibNew.Mathlib.Basic.ENNReal.Basic
import WellDefinedMathlibNew.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlibNew.Mathlib.Order.Filter.Cofinite
import WellDefinedMathlibNew.Mathlib.Order.Interval.Multiset
import WellDefinedMathlibNew.Mathlib.Order.SuccPred.Basic
import WellDefinedMathlibNew.Mathlib.Order.UpperLower.Closure
import WellDefinedMathlibNew.Mathlib.Topology.Defs.Filter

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
