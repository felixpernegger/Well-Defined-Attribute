module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant
public import WellDefinedMathlib.Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Well-definedness tags for `Mathlib.Analysis.Calculus.Gradient.Basic`

The tags that can first be stated in `Mathlib.Analysis.Calculus.Gradient.Basic` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def gradientWithin.{u_1, u_2} {𝕜 : Type u_1} {F : Type u_2} [RCLike 𝕜]
--|    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] (f : F → 𝕜)
--|    (s : Set F) (x : F) : F
--|   Gradient of `f` at the point `x` within the set `s`, if it exists.  Zero otherwise.
--|
--|   If the derivative exists (i.e., `∃ f', HasGradientWithinAt f f' s x`), then `f x' = f x + ⟨f',
--|   x' - x⟩ + o (x' - x)` where `x'` converges to `x` inside `s`.
-- Questionable: as `fderivWithin` (which it is built from): only the documented
-- non-differentiable junk `0`; no `UniqueDiffWithinAt 𝕜 s x`.
declare_well_defined {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (f : F → 𝕜) (s : Set F) (x : F) :
  gradientWithin f s x if DifferentiableWithinAt 𝕜 f s x

--| def gradient.{u_1, u_2} {𝕜 : Type u_1} {F : Type u_2} [RCLike 𝕜] [NormedAddCommGroup F]
--|    [InnerProductSpace 𝕜 F] [CompleteSpace F] (f : F → 𝕜) (x : F) : F
--|   Gradient of `f` at the point `x`, if it exists.  Zero otherwise. Denoted as `∇` within the
--|   Gradient namespace.
--|
--|   If the derivative exists (i.e., `∃ f', HasGradientAt f f' x`), then `f x' = f x + ⟨f', x' - x⟩
--|   + o (x' - x)` where `x'` converges to `x`.
-- As `fderiv`: documented `0` if `f` is not differentiable at `x`.
declare_well_defined {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (f : F → 𝕜) (x : F) :
  gradient f x if DifferentiableAt 𝕜 f x

/-! ## Tags of operations not declared in this module -/
