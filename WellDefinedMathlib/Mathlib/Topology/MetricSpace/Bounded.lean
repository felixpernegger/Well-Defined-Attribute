module

public import Mathlib.Topology.MetricSpace.Bounded
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Basic.ENNReal.Basic
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Topology.MetricSpace.Bounded`

The tags that can first be stated in `Mathlib.Topology.MetricSpace.Bounded` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Metric.diam.{u} {α : Type u} [PseudoMetricSpace α] (s : Set α) : ℝ
--|   The diameter of a set in a metric space. To get controllable behavior even when the diameter
--|   should be infinite, we express it in terms of the `ediam`
-- `ENNReal.toReal (ediam s)`: `0` for unbounded sets (`diam_eq_zero_of_unbounded`), where the
-- diameter is infinite.
declare_well_defined {α : Type*} [PseudoMetricSpace α] (s : Set α) :
  Metric.diam s if Bornology.IsBounded s by
  · exact Metric.isBounded_iff_ediam_ne_top.1 h_wd

/-! ## Tags of operations not declared in this module -/
