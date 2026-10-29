module

public import Mathlib.Analysis.Convolution
import all Mathlib.Analysis.Convolution
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Well-definedness tags for `Mathlib.Analysis.Convolution`

Mirror of `Mathlib.Analysis.Convolution` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Analysis.Convolution`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.ConvolutionExistsAt.{u𝕜, uG, uE, uE', uF} {𝕜 : Type u𝕜} {G : Type uG}
--|    {E : Type uE} {E' : Type uE'} {F : Type uF} [NormedAddCommGroup E]
--|    [NormedAddCommGroup E'] [NormedAddCommGroup F] [NontriviallyNormedField 𝕜]
--|    [NormedSpace 𝕜 E] [NormedSpace 𝕜 E'] [NormedSpace 𝕜 F] [MeasurableSpace G] [Sub G]
--|    (f : G → E) (g : G → E') (x : G) (L : E →L[𝕜] E' →L[𝕜] F)
--|    (μ : MeasureTheory.Measure G := by volume_tac) : Prop
--|   The convolution of `f` and `g` exists at `x` when the function `t ↦ L (f t) (g (x - t))` is
--|   integrable. There are various conditions on `f` and `g` to prove this.
-- total

--| def MeasureTheory.ConvolutionExists.{u𝕜, uG, uE, uE', uF} {𝕜 : Type u𝕜} {G : Type uG}
--|    {E : Type uE} {E' : Type uE'} {F : Type uF} [NormedAddCommGroup E]
--|    [NormedAddCommGroup E'] [NormedAddCommGroup F] [NontriviallyNormedField 𝕜]
--|    [NormedSpace 𝕜 E] [NormedSpace 𝕜 E'] [NormedSpace 𝕜 F] [MeasurableSpace G] [Sub G]
--|    (f : G → E) (g : G → E') (L : E →L[𝕜] E' →L[𝕜] F)
--|    (μ : MeasureTheory.Measure G := by volume_tac) : Prop
--|   The convolution of `f` and `g` exists when the function `t ↦ L (f t) (g (x - t))` is
--|   integrable for all `x : G`. There are various conditions on `f` and `g` to prove this.
-- total

--| def MeasureTheory.convolution.{u𝕜, uG, uE, uE', uF} {𝕜 : Type u𝕜} {G : Type uG}
--|    {E : Type uE} {E' : Type uE'} {F : Type uF} [NormedAddCommGroup E]
--|    [NormedAddCommGroup E'] [NormedAddCommGroup F] [NontriviallyNormedField 𝕜]
--|    [NormedSpace 𝕜 E] [NormedSpace 𝕜 E'] [NormedSpace 𝕜 F] [MeasurableSpace G]
--|    [NormedSpace ℝ F] [Sub G] (f : G → E) (g : G → E') (L : E →L[𝕜] E' →L[𝕜] F)
--|    (μ : MeasureTheory.Measure G := by volume_tac) : G → F
--|   The convolution of two functions `f` and `g` with respect to a continuous bilinear map `L` and
--|   measure `μ`. It is defined to be `(f ⋆[L, μ] g) x = ∫ t, L (f t) (g (x - t)) ∂μ`.
-- A Bochner integral: junk `0` where it does not exist (`ConvolutionExistsAt`, the
-- module's own notion of well-definedness) or for incomplete `F`.
declare_well_defined {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedAddCommGroup E'] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 E']
    [NormedSpace 𝕜 F] [NormedSpace ℝ F] [MeasurableSpace G] [Sub G] (f : G → E) (g : G → E')
    (L : E →L[𝕜] E' →L[𝕜] F) (μ : MeasureTheory.Measure G) (x : G) :
  MeasureTheory.convolution f g L μ x if
  [CompleteSpace F, MeasureTheory.ConvolutionExistsAt f g x L μ] by
  · exact h_wd_2

--| def MeasureTheory.posConvolution.{uE, uE', uF} {E : Type uE} {E' : Type uE'} {F : Type uF}
--|    [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F]
--|    [NormedSpace ℝ E] [NormedSpace ℝ E'] [NormedSpace ℝ F] (f : ℝ → E) (g : ℝ → E')
--|    (L : E →L[ℝ] E' →L[ℝ] F) (ν : MeasureTheory.Measure ℝ := by volume_tac) : ℝ → F
--|   The forward convolution of two functions `f` and `g` on `ℝ`, with respect to a continuous
--|   bilinear map `L` and measure `ν`. It is defined to be the function mapping `x` to `∫ t in
--|   0..x, L (f t) (g (x - t)) ∂ν` if `0 < x`, and 0 otherwise.
-- `0` for `x ≤ 0` is documented (and honest: `posConvolution_eq_convolution_indicator`);
-- for `0 < x` an interval integral, junk `0` if not integrable or for incomplete `F`.
-- trusted: false obligation, the unfolded body needs `IntervalIntegrable` at every `x`, not only
-- the given one under `0 < x`
declare_well_defined trusted {E E' F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E']
    [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ E'] [NormedSpace ℝ F] (f : ℝ → E)
    (g : ℝ → E') (L : E →L[ℝ] E' →L[ℝ] F) (ν : MeasureTheory.Measure ℝ) (x : ℝ) :
  MeasureTheory.posConvolution f g L ν x if
  [CompleteSpace F, 0 < x → IntervalIntegrable (fun t => L (f t) (g (x - t))) ν 0 x]

/-! ## Tags of operations not declared in this module -/
