import Mathlib.Probability.Moments.CovarianceBilinDual
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
import WellDefinedMathlib.Mathlib.Analysis.Normed.Algebra.Exponential
import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import WellDefinedMathlib.Mathlib.Probability.Kernel.Composition.CompProd
import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedMathlib.Mathlib.RingTheory.Polynomial.Bernstein

/-!
# Well-definedness tags for `Mathlib.Probability.Moments.CovarianceBilinDual`

Mirror of `Mathlib.Probability.Moments.CovarianceBilinDual` (see `old/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Probability.Moments.CovarianceBilinDual`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def StrongDual.toLpₗ.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
--|    {mE : MeasurableSpace E} {𝕜 : Type u_2} [NontriviallyNormedField 𝕜]
--|    [NormedSpace 𝕜 E] (μ : MeasureTheory.Measure E) (p : ENNReal) :
--|    StrongDual 𝕜 E →ₗ[𝕜] ↥(MeasureTheory.Lp 𝕜 p μ)
--|   Linear map from the dual to `Lp` equal to `MemLp.toLp` if `MemLp id p μ` and to 0 otherwise.
-- `𝕜` is not determined by `μ p`, hence the named argument.
declare_well_defined {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] (μ : MeasureTheory.Measure E) (p : ENNReal) :
    StrongDual.toLpₗ (𝕜 := 𝕜) μ p if MeasureTheory.MemLp id p μ

--| def StrongDual.toLp.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
--|    {mE : MeasurableSpace E} {𝕜 : Type u_2} [RCLike 𝕜] [NormedSpace 𝕜 E]
--|    [OpensMeasurableSpace E] (μ : MeasureTheory.Measure E) (p : ENNReal)
--|    [Fact (1 ≤ p)] : StrongDual 𝕜 E →L[𝕜] ↥(MeasureTheory.Lp 𝕜 p μ)
--|   Continuous linear map from the dual to `Lp` equal to `MemLp.toLp` if `MemLp id p μ` and to 0
--|   otherwise.
declare_well_defined {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {𝕜 : Type*}
    [RCLike 𝕜] [NormedSpace 𝕜 E] [OpensMeasurableSpace E] (μ : MeasureTheory.Measure E)
    (p : ENNReal) [Fact (1 ≤ p)] :
    StrongDual.toLp (𝕜 := 𝕜) μ p if MeasureTheory.MemLp id p μ

--| def ProbabilityTheory.uncenteredCovarianceBilinDual.{u_1} {E : Type u_1}
--|    [NormedAddCommGroup E] {mE : MeasurableSpace E} [NormedSpace ℝ E]
--|    [OpensMeasurableSpace E] (μ : MeasureTheory.Measure E) :
--|    StrongDual ℝ E →L[ℝ] StrongDual ℝ E →L[ℝ] ℝ
--|   Continuous bilinear form with value `∫ x, L₁ x * L₂ x ∂μ` on `(L₁, L₂)`. This is equal to the
--|   covariance only if `μ` is centered.
-- `0` if not `MemLp id 2 μ` (`uncenteredCovarianceBilinDual_of_not_memLp`), via `toLp`.
declare_well_defined {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [NormedSpace ℝ E]
    [OpensMeasurableSpace E] (μ : MeasureTheory.Measure E) :
  ProbabilityTheory.uncenteredCovarianceBilinDual μ if MeasureTheory.MemLp id 2 μ

--| def ProbabilityTheory.covarianceBilinDual.{u_1} {E : Type u_1} [NormedAddCommGroup E]
--|    {mE : MeasurableSpace E} [NormedSpace ℝ E] [BorelSpace E]
--|    (μ : MeasureTheory.Measure E) : StrongDual ℝ E →L[ℝ] StrongDual ℝ E →L[ℝ] ℝ
--|   Continuous bilinear form with value `∫ x, (L₁ x - μ[L₁]) * (L₂ x - μ[L₂]) ∂μ` on `(L₁, L₂)` if
--|   `MemLp id 2 μ`. If not, we set it to zero.
-- The junk `0` is documented in the bullet right after the hit. `IsFiniteMeasure μ` and
-- `CompleteSpace E` are the hypotheses of `covarianceBilinDual_apply`: without them the centering
-- `∫ x, x ∂μ` can be the Bochner junk `0` (questionable, drop them if too restrictive).
declare_well_defined {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedSpace ℝ E] [BorelSpace E] (μ : MeasureTheory.Measure E) :
    ProbabilityTheory.covarianceBilinDual μ if
      [MeasureTheory.MemLp id 2 μ, MeasureTheory.IsFiniteMeasure μ, CompleteSpace E]

/-! ## Tags of operations not declared in this module -/
