module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import all Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Group.Submonoid.Membership
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.GroupWithZero.NonZeroDivisors`

Mirror of `Mathlib.Algebra.GroupWithZero.NonZeroDivisors` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Algebra.GroupWithZero.NonZeroDivisors`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def nonZeroDivisorsLeft.{u_1} (M₀ : Type u_1) [MonoidWithZero M₀] : Submonoid M₀
--|   The collection of elements of a `MonoidWithZero` that are not left zero divisors form a
--|   `Submonoid`.
-- total

--| def nonZeroDivisorsRight.{u_1} (M₀ : Type u_1) [MonoidWithZero M₀] : Submonoid M₀
--|   The collection of elements of a `MonoidWithZero` that are not right zero divisors form a
--|   `Submonoid`.
-- total

--| def nonZeroDivisors.{u_1} (M₀ : Type u_1) [MonoidWithZero M₀] : Submonoid M₀
--|   The submonoid of non-zero-divisors of a `MonoidWithZero` `M₀`.
-- total

--| def nonZeroSMulDivisors.{u_1, u_2} (M₀ : Type u_1) [MonoidWithZero M₀] (M : Type u_2)
--|    [Zero M] [MulAction M₀ M] : Submonoid M₀
--|   Let `M₀` be a monoid with zero and `M` an additive monoid with an `M₀`-action, then the
--|   collection of non-zero smul-divisors forms a submonoid.
--|
--|   These elements are also called `M`-regular.
-- total

--| instance instLeftCancelMonoidSubtypeMemSubmonoidNonZeroDivisorsOfIsLeftCancelMulZero.{u_2}
--|    {M₀ : Type u_2} [MonoidWithZero M₀] [Nontrivial M₀] [IsLeftCancelMulZero M₀] :
--|    LeftCancelMonoid ↥(nonZeroDivisors M₀)

--| instance instRightCancelMonoidSubtypeMemSubmonoidNonZeroDivisorsOfIsRightCancelMulZero.{u_2}
--|    {M₀ : Type u_2} [MonoidWithZero M₀] [Nontrivial M₀] [IsRightCancelMulZero M₀] :
--|    RightCancelMonoid ↥(nonZeroDivisors M₀)

--| def nonZeroDivisorsEquivUnits.{u_1} {G₀ : Type u_1} [GroupWithZero G₀] :
--|    ↥(nonZeroDivisors G₀) ≃* G₀ˣ
--|   Canonical isomorphism between the non-zero-divisors and units of a group with zero.
-- total

--| def unitsNonZeroDivisorsEquiv.{u_1} {M₀ : Type u_1} [MonoidWithZero M₀] :
--|    (↥(nonZeroDivisors M₀))ˣ ≃* M₀ˣ
--|   The units of the monoid of non-zero divisors of `M₀` are equivalent to the units of `M₀`.
-- total

--| def associatesNonZeroDivisorsEquiv.{u_1} {M₀ : Type u_1} [CommMonoidWithZero M₀] :
--|    ↥(nonZeroDivisors (Associates M₀)) ≃* Associates ↥(nonZeroDivisors M₀)
--|   The non-zero divisors of associates of a monoid with zero `M₀` are isomorphic to the
--|   associates of the non-zero divisors of `M₀` under the map `⟨⟦a⟧, _⟩ ↦ ⟦⟨a, _⟩⟧`.
-- total

/-! ## Tags of operations not declared in this module -/
