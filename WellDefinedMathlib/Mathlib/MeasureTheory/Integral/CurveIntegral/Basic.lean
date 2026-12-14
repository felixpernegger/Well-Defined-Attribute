module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import all Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Integral.CurveIntegral.Basic`

The tags that can first be stated in `Mathlib.MeasureTheory.Integral.CurveIntegral.Basic` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def curveIntegral.{u_4, u_5, u_6} {𝕜 : Type u_4} {E : Type u_5} {F : Type u_6} [RCLike 𝕜]
--|    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
--|    {a b : E} (ω : E → E →L[𝕜] F) (γ : Path a b) : F
--|   Integral of a 1-form `ω : E → E →L[𝕜] F` along a path `γ`, defined as $\int_0^1
--|   \omega(\gamma(t))(\gamma'(t))$.
--|
--|   The actual definition uses `curveIntegralFun` which uses `Path.extend γ` and `derivWithin
--|   (Path.extend γ) (Set.Icc 0 1) t`, because calculus-related definitions in Mathlib expect
--|   globally defined functions as arguments.
-- As `intervalIntegral`: `0` for an incomplete codomain (`curveIntegral_of_not_completeSpace`)
-- or a non-integrable `curveIntegralFun`. The module docstring adds that the definition makes
-- sense for piecewise `C¹` paths; that regularity is not expressible simply and is not tagged.
declare_well_defined {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {a b : E} (ω : E → E →L[𝕜] F) (γ : Path a b) :
  curveIntegral ω γ if [CompleteSpace F, CurveIntegrable ω γ] by
  exact h_wd_2

/-! ## Tags of operations not declared in this module -/
