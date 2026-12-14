module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Logic.Function.Iterate

/-!
# Well-definedness tags for `Mathlib.Algebra.GroupWithZero.Units.Basic`

The tags that can first be stated in `Mathlib.Algebra.GroupWithZero.Units.Basic` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Ring.inverse.{u_2} {M₀ : Type u_2} [MonoidWithZero M₀] : M₀ → M₀
--|   Introduce a function `inverse` on a monoid with zero `M₀`, which sends `x` to `x⁻¹` if `x` is
--|   invertible and to `0` otherwise.  This definition is somewhat ad hoc, but one needs a fully
--|   (rather than partially) defined inverse function for some purposes, including for calculus.
--|
--|   Note that while this is in the `Ring` namespace for brevity, it requires the weaker assumption
--|   `MonoidWithZero M₀` instead of `Ring M₀`.
-- Questionable: the docstring documents `inverse x = 0` for non-units ("somewhat ad
-- hoc"), as `x / 0 = 0` (`Ring.inverse_non_unit`).
declare_well_defined {M₀ : Type*} [MonoidWithZero M₀] (x : M₀) : Ring.inverse x if IsUnit x

/-! ## Tags of operations not declared in this module -/
