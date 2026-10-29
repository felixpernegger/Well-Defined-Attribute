module

public import Mathlib.Probability.Moments.CovarianceBilinDual
import all Mathlib.Probability.Moments.CovarianceBilinDual
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Probability.Moments.Variance

/-!
# Well-definedness tags for `Mathlib.Probability.Moments.CovarianceBilinDual`

Mirror of `Mathlib.Probability.Moments.CovarianceBilinDual` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Probability.Moments.CovarianceBilinDual`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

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
declare_well_defined {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedSpace ℝ E]
    [OpensMeasurableSpace E] (μ : MeasureTheory.Measure E) :
  ProbabilityTheory.uncenteredCovarianceBilinDual μ if MeasureTheory.MemLp id 2 μ by
  · infer_instance
  · exact MeasureTheory.L2.integrable_inner p.1 p.2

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
      [MeasureTheory.MemLp id 2 μ, MeasureTheory.IsFiniteMeasure μ, CompleteSpace E] by
  · exact h_wd_1.integrable (by norm_num)
  · exact (h_wd_1.aestronglyMeasurable.sub MeasureTheory.aestronglyMeasurable_const).aemeasurable
  · have hm : MeasureTheory.AEStronglyMeasurable (fun x : E => x - ∫ y, y ∂μ) μ :=
      h_wd_1.aestronglyMeasurable.sub MeasureTheory.aestronglyMeasurable_const
    have hemb := (Homeomorph.subRight (∫ y, y ∂μ)).measurableEmbedding
    have h2 : MeasureTheory.AEStronglyMeasurable
        (id ∘ ⇑(Homeomorph.subRight (∫ y, y ∂μ))) μ := hm
    exact (MeasureTheory.memLp_map_measure_iff (f := fun x : E => x - ∫ y, y ∂μ) (g := id)
      (hemb.aestronglyMeasurable_map_iff.2 h2) hm.aemeasurable).2
      (h_wd_1.sub (MeasureTheory.memLp_const _))

/-! ## Tags of operations not declared in this module -/
