module

public import Mathlib.Topology.MetricSpace.Bounded
import all Mathlib.Topology.MetricSpace.Bounded
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Notation.Indicator
public import WellDefinedMathlib.Mathlib.Topology.EMetricSpace.Diam

/-!
# Well-definedness tags for `Mathlib.Topology.MetricSpace.Bounded`

Mirror of `Mathlib.Topology.MetricSpace.Bounded` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Topology.MetricSpace.Bounded`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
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
