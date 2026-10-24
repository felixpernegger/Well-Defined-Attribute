import Mathlib.Topology.MetricSpace.HausdorffDimension
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
import WellDefinedMathlib.Mathlib.Analysis.InnerProductSpace.PiL2
import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Restrict

/-!
# Well-definedness tags for `Mathlib.Topology.MetricSpace.HausdorffDimension`

Mirror of `Mathlib.Topology.MetricSpace.HausdorffDimension` (see `old/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Topology.MetricSpace.HausdorffDimension`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def dimH.{u_2} {X : Type u_2} [EMetricSpace X] (s : Set X) : ENNReal
--|   Hausdorff dimension of a set in an (e)metric space.
-- In `ℝ≥0∞`; `dimH ∅ = 0` is the supremum of no dimensions.
-- total

/-! ## Tags of operations not declared in this module -/
