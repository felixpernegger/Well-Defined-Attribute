module

public import Mathlib.GroupTheory.Exponent
import all Mathlib.GroupTheory.Exponent
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.OrderOfElement
public import WellDefinedMathlib.Mathlib.Order.Filter.Defs

/-!
# Well-definedness tags for `Mathlib.GroupTheory.Exponent`

Mirror of `Mathlib.GroupTheory.Exponent` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.GroupTheory.Exponent`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Monoid.ExponentExists.{u} (G : Type u) [Monoid G] : Prop
--|   A predicate on a monoid saying that there is a positive integer `n` such that `g ^ n = 1` for
--|   all `g`.
-- total

--| def AddMonoid.ExponentExists.{u} (G : Type u) [AddMonoid G] : Prop
--|   A predicate on an additive monoid saying that there is a positive integer `n` such that `n • g
--|   = 0` for all `g`.
-- total

--| def Monoid.exponent.{u} (G : Type u) [Monoid G] : ℕ
--|   The exponent of a group is the smallest positive integer `n` such that `g ^ n = 1` for all `g
--|   ∈ G` if it exists, otherwise it is zero by convention.
-- Questionable: `0` if no exponent exists is documented as a convention (as `orderOf`).
declare_well_defined (G : Type*) [Monoid G] : Monoid.exponent G if Monoid.ExponentExists G

--| def AddMonoid.exponent.{u} (G : Type u) [AddMonoid G] : ℕ
--|   The exponent of an additive group is the smallest positive integer `n` such that `n • g = 0`
--|   for all `g ∈ G` if it exists, otherwise it is zero by convention.
-- Questionable: `0` if no exponent exists is documented as a convention (as
-- `addOrderOf`).
declare_well_defined (G : Type*) [AddMonoid G] :
  AddMonoid.exponent G if AddMonoid.ExponentExists G

--| abbrev commMonoidOfExponentTwo.{u} {G : Type u} [Monoid G] [IsCancelMul G]
--|    (hG : Monoid.exponent G = 2) : CommMonoid G
--|   Any cancellative monoid of exponent two is abelian.
-- total

--| abbrev addCommMonoidOfExponentTwo.{u} {G : Type u} [AddMonoid G] [IsCancelAdd G]
--|    (hG : AddMonoid.exponent G = 2) : AddCommMonoid G
--|   Any additive group of exponent two is abelian.
-- total

/-! ## Tags of operations not declared in this module -/
