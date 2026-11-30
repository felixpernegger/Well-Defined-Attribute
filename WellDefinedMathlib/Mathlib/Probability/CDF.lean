module

public import Mathlib.Probability.CDF
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Gauge
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Affine.Isometry
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Hadamard
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.Bochner.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntegrableOn
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import WellDefinedMathlib.Mathlib.Probability.Kernel.Composition.CompProd

/-!
# Well-definedness tags for `Mathlib.Probability.CDF`

Mirror of `Mathlib.Probability.CDF` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Probability.CDF`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def ProbabilityTheory.cdf (μ : MeasureTheory.Measure ℝ) : StieltjesFunction ℝ
--|   Cumulative distribution function of a real measure. The definition currently makes sense only
--|   for probability measures. In that case, it satisfies `cdf μ x = μ.real (Iic x)` (see
--|   `ProbabilityTheory.cdf_eq_real`).
-- "The definition currently makes sense only for probability measures": otherwise it is the
-- `condCDF` of `dirac.prod μ` (normalized, or junk for infinite `μ`), not `x ↦ μ.real (Iic x)`.
declare_well_defined (μ : MeasureTheory.Measure ℝ) :
  ProbabilityTheory.cdf μ if MeasureTheory.IsProbabilityMeasure μ by
  · infer_instance

/-! ## Tags of operations not declared in this module -/
