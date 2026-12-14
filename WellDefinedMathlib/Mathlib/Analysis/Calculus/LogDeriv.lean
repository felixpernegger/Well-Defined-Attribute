module

public import Mathlib.Analysis.Calculus.LogDeriv
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
public import WellDefinedMathlib.Mathlib.Analysis.SpecificLimits.Normed
public import WellDefinedMathlib.Mathlib.GroupTheory.OrderOfElement

/-!
# Well-definedness tags for `Mathlib.Analysis.Calculus.LogDeriv`

The tags that can first be stated in `Mathlib.Analysis.Calculus.LogDeriv` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def logDeriv.{u_1, u_2} {𝕜 : Type u_1} {𝕜' : Type u_2} [NontriviallyNormedField 𝕜]
--|    [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] (f : 𝕜 → 𝕜') (x : 𝕜) : 𝕜'
--|   The logarithmic derivative of a function defined as `deriv f /f`. Note that it will be zero at
--|   `x` if `f` is not DifferentiableAt `x`.
-- Questionable: the docstring documents `0` where `f` is not differentiable (the `deriv` junk);
-- also `deriv f x / 0 = 0` where `f x = 0` (undocumented).
declare_well_defined {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] (f : 𝕜 → 𝕜') (x : 𝕜) :
  logDeriv f x if [DifferentiableAt 𝕜 f x, f x ≠ 0]

/-! ## Tags of operations not declared in this module -/
