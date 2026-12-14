module

public import Mathlib.Probability.CDF
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Gauge
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.Bochner.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntegrableOn
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import WellDefinedMathlib.Mathlib.Probability.Kernel.Composition.CompProd

/-!
# Well-definedness tags for `Mathlib.Probability.CDF`

The tags that can first be stated in `Mathlib.Probability.CDF` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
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
