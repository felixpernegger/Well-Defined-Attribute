module

public import FormalConjecturesForMathlib.Topology.MetricSpace.MetricSeparated
import all FormalConjecturesForMathlib.Topology.MetricSpace.MetricSeparated
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Basic.ENNReal.Basic
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Order.Filter.Cofinite
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Topology.MetricSpace.MetricSeparated`

Mirror of `FormalConjecturesForMathlib.Topology.MetricSpace.MetricSeparated` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Topology.MetricSpace.MetricSeparated`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Metric.IsSeparated'.{u_1} {X : Type u_1} [PseudoEMetricSpace X] (ε : ENNReal)
--|    (s : Set X) : Prop
--|   A set `s` is `≥ ε`-separated if its elements are pairwise at distance greater or equal to `ε`
--|   from each other.
-- total

/-! ## Tags of operations not declared in this module -/
