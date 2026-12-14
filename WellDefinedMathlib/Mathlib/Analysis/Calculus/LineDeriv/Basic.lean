module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
public import WellDefinedMathlib.Mathlib.Analysis.SpecificLimits.Normed

/-!
# Well-definedness tags for `Mathlib.Analysis.Calculus.LineDeriv.Basic`

The tags that can first be stated in `Mathlib.Analysis.Calculus.LineDeriv.Basic` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def lineDerivWithin.{u_1, u_2, u_3} (𝕜 : Type u_1) [NontriviallyNormedField 𝕜]
--|    {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : Type u_3}
--|    [AddCommGroup E] [Module 𝕜 E] (f : E → F) (s : Set E) (x v : E) : F
--|   Line derivative of `f` at the point `x` in the direction `v` within the set `s`, if it exists.
--|   Zero otherwise.
--|
--|   If the line derivative exists (i.e., `∃ f', HasLineDerivWithinAt 𝕜 f f' s x v`), then `f (x +
--|   t v) = f x + t lineDerivWithin 𝕜 f s x v + o (t)` when `t` tends to `0` and `x + t v ∈ s`.
-- Questionable: No uniqueness of the derivative of `t ↦ f (x + t • v)` within the
-- preimage of `s` at `0`, as for `derivWithin`; only the documented non-differentiable junk.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*}
    [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {E : Type*} [AddCommGroup E] [Module 𝕜 E] (f : E → F) (s : Set E)
    (x v : E) :
  lineDerivWithin 𝕜 f s x v if LineDifferentiableWithinAt 𝕜 f s x v by
  · exact h_wd

--| def lineDeriv.{u_1, u_2, u_3} (𝕜 : Type u_1) [NontriviallyNormedField 𝕜] {F : Type u_2}
--|    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : Type u_3} [AddCommGroup E]
--|    [Module 𝕜 E] (f : E → F) (x v : E) : F
--|   Line derivative of `f` at the point `x` in the direction `v`, if it exists.  Zero otherwise.
--|
--|   If the line derivative exists (i.e., `∃ f', HasLineDerivAt 𝕜 f f' x v`), then `f (x + t v) = f
--|   x + t lineDeriv 𝕜 f x v + o (t)` when `t` tends to `0`.
-- As `deriv`: documented `0` if `f` is not line-differentiable at `x` along `v`.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*}
    [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {E : Type*} [AddCommGroup E] [Module 𝕜 E] (f : E → F) (x v : E) :
  lineDeriv 𝕜 f x v if LineDifferentiableAt 𝕜 f x v by
  · exact h_wd

/-! ## Tags of operations not declared in this module -/
