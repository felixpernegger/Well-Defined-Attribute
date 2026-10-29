module

public import Mathlib.Analysis.Calculus.Gradient.Basic
import all Mathlib.Analysis.Calculus.Gradient.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
public import WellDefinedMathlib.Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Well-definedness tags for `Mathlib.Analysis.Calculus.Gradient.Basic`

Mirror of `Mathlib.Analysis.Calculus.Gradient.Basic` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Analysis.Calculus.Gradient.Basic`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def HasGradientAtFilter.{u_1, u_2} {𝕜 : Type u_1} {F : Type u_2} [RCLike 𝕜]
--|    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] (f : F → 𝕜)
--|    (f' x : F) (L : Filter F) : Prop
--|   A function `f` has the gradient `f'` as derivative along the filter `L` if `f x' = f x + ⟨f',
--|   x' - x⟩ + o (x' - x)` when `x'` converges along the filter `L`.
-- total

--| def HasGradientWithinAt.{u_1, u_2} {𝕜 : Type u_1} {F : Type u_2} [RCLike 𝕜]
--|    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] (f : F → 𝕜)
--|    (f' : F) (s : Set F) (x : F) : Prop
--|   `f` has the gradient `f'` at the point `x` within the subset `s` if `f x' = f x + ⟨f', x' - x⟩
--|   + o (x' - x)` where `x'` converges to `x` inside `s`.
-- total

--| def HasGradientAt.{u_1, u_2} {𝕜 : Type u_1} {F : Type u_2} [RCLike 𝕜]
--|    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] (f : F → 𝕜)
--|    (f' x : F) : Prop
--|   `f` has the gradient `f'` at the point `x` if `f x' = f x + ⟨f', x' - x⟩ + o (x' - x)` where
--|   `x'` converges to `x`.
-- total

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
