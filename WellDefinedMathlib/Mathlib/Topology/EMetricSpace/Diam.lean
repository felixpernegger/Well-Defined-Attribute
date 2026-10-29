module

public import Mathlib.Topology.EMetricSpace.Diam
import all Mathlib.Topology.EMetricSpace.Diam
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Basic.ENNReal.Basic
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Order.Filter.Cofinite
public import WellDefinedMathlib.Mathlib.Order.Interval.Multiset
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Topology.EMetricSpace.Diam`

Mirror of `Mathlib.Topology.EMetricSpace.Diam` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Topology.EMetricSpace.Diam`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Metric.ediam.{u_2} {X : Type u_2} [EDist X] (s : Set X) : ENNReal
--|   The diameter of a set in a pseudoemetric space as an extended nonnegative real number.
-- `∞` for unbounded sets: an honest value in `ℝ≥0∞`; `ediam ∅ = 0` is the
-- supremum of nothing.
-- total

/-! ## Tags of operations not declared in this module -/
