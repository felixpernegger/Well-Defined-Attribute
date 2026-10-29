module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
import all Mathlib.Algebra.GroupWithZero.Units.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Basic.IsEmpty.Defs
public import WellDefinedMathlib.Mathlib.Logic.Function.Iterate

/-!
# Well-definedness tags for `Mathlib.Algebra.GroupWithZero.Units.Basic`

Mirror of `Mathlib.Algebra.GroupWithZero.Units.Basic` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Algebra.GroupWithZero.Units.Basic`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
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

--| def Units.mk0.{u_3} {G₀ : Type u_3} [GroupWithZero G₀] (a : G₀) (ha : a ≠ 0) : G₀ˣ
--|   Embed a non-zero element of a `GroupWithZero` into the unit group. By combining this function
--|   with the operations on units, or the `/ₚ` operation, it is possible to write a division as a
--|   partial function with three arguments.
-- The proof argument guards `a ≠ 0`.
-- total

--| instance CommGroupWithZero.toDivisionCommMonoid.{u_3} {G₀ : Type u_3} [CommGroupWithZero G₀] :
--|    DivisionCommMonoid G₀

--| def groupWithZeroOfIsUnitOrEqZero.{u_4} {M : Type u_4} [Nontrivial M]
--|    [hM : MonoidWithZero M] (h : ∀ (a : M), IsUnit a ∨ a = 0) : GroupWithZero M
--|   Constructs a `GroupWithZero` structure on a `MonoidWithZero` consisting only of units and 0.
-- total

--| def commGroupWithZeroOfIsUnitOrEqZero.{u_4} {M : Type u_4} [Nontrivial M]
--|    [hM : CommMonoidWithZero M] (h : ∀ (a : M), IsUnit a ∨ a = 0) : CommGroupWithZero M
--|   Constructs a `CommGroupWithZero` structure on a `CommMonoidWithZero` consisting only of units
--|   and 0.
-- total

/-! ## Tags of operations not declared in this module -/
