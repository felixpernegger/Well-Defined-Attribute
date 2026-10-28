import Mathlib.Probability.CDF
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import WellDefinedMathlibNew.Mathlib.Analysis.Convex.Gauge
import WellDefinedMathlibNew.Mathlib.Analysis.Normed.Affine.Isometry
import WellDefinedMathlibNew.Mathlib.MeasureTheory.Integral.Bochner.Basic
import WellDefinedMathlibNew.Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import WellDefinedMathlibNew.Mathlib.Probability.Kernel.Composition.CompProd

/-!
# Well-definedness tags for `Mathlib.Probability.CDF`

Mirror of `Mathlib.Probability.CDF` (see `new/scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Probability.CDF`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def ProbabilityTheory.cdf (μ : MeasureTheory.Measure ℝ) : StieltjesFunction ℝ
--|   Cumulative distribution function of a real measure. The definition currently makes sense only
--|   for probability measures. In that case, it satisfies `cdf μ x = μ.real (Iic x)` (see
--|   `ProbabilityTheory.cdf_eq_real`).
-- "The definition currently makes sense only for probability measures": otherwise it is the
-- `condCDF` of `dirac.prod μ` (normalized, or junk for infinite `μ`), not `x ↦ μ.real (Iic x)`.
declare_well_defined trusted (μ : MeasureTheory.Measure ℝ) :
  ProbabilityTheory.cdf μ if MeasureTheory.IsProbabilityMeasure μ

/-! ## Tags of operations not declared in this module -/
