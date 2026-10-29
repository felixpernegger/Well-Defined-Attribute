module

public import Mathlib.Analysis.Calculus.LogDeriv
import all Mathlib.Analysis.Calculus.LogDeriv
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Operator.Mul
public import WellDefinedMathlib.Mathlib.Analysis.SpecificLimits.Normed
public import WellDefinedMathlib.Mathlib.GroupTheory.OrderOfElement
public import WellDefinedMathlib.Mathlib.GroupTheory.Perm.Sign

/-!
# Well-definedness tags for `Mathlib.Analysis.Calculus.LogDeriv`

Mirror of `Mathlib.Analysis.Calculus.LogDeriv` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Analysis.Calculus.LogDeriv`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def logDeriv.{u_1, u_2} {𝕜 : Type u_1} {𝕜' : Type u_2} [NontriviallyNormedField 𝕜]
--|    [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] (f : 𝕜 → 𝕜') (x : 𝕜) : 𝕜'
--|   The logarithmic derivative of a function defined as `deriv f /f`. Note that it will be zero at
--|   `x` if `f` is not DifferentiableAt `x`.
-- Questionable: the docstring documents `0` where `f` is not differentiable (the `deriv` junk);
-- also `deriv f x / 0 = 0` where `f x = 0` (undocumented).
-- trusted: false obligation, `logDeriv f` unfolds to `deriv f / f` over an unbound point, needing
-- differentiability everywhere
declare_well_defined trusted {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] (f : 𝕜 → 𝕜') (x : 𝕜) :
  logDeriv f x if [DifferentiableAt 𝕜 f x, f x ≠ 0]

/-! ## Tags of operations not declared in this module -/
