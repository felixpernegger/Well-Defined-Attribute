module

public import Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Equiv.Defs
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
public import WellDefinedMathlib.Mathlib.Data.Set.Operations

/-!
# Well-definedness tags for `Mathlib.Data.Int.Cast.Lemmas`

Mirror of `Mathlib.Data.Int.Cast.Lemmas` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Int.Cast.Lemmas`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Int.ofNatHom : ℕ →+* ℤ
--|   Coercion `ℕ → ℤ` as a `RingHom`.
-- total

--| def Int.castAddHom.{u_4} (α : Type u_4) [AddGroupWithOne α] : ℤ →+ α
--|   `coe : ℤ → α` as an `AddMonoidHom`.
-- total

--| def Int.castRingHom.{u_2} (α : Type u_2) [NonAssocRing α] : ℤ →+* α
--|   `coe : ℤ → α` as a `RingHom`.
-- total

--| def zmultiplesHom.{u_3} (β : Type u_3) [AddGroup β] : β ≃ (ℤ →+ β)
--|   Additive homomorphisms from `ℤ` are defined by the image of `1`.
-- total

--| def zpowersHom.{u_2} (α : Type u_2) [Group α] : α ≃ (Multiplicative ℤ →* α)
--|   Monoid homomorphisms from `Multiplicative ℤ` are defined by the image of `Multiplicative.ofAdd
--|   1`.
-- total

--| def zmultiplesAddHom.{u_3} (β : Type u_3) [AddCommGroup β] : β ≃+ (ℤ →+ β)
--|   If `α` is commutative, `zmultiplesHom` is an additive equivalence.
-- total

--| def zpowersMulHom.{u_2} (α : Type u_2) [CommGroup α] : α ≃* (Multiplicative ℤ →* α)
--|   If `α` is commutative, `zpowersHom` is a multiplicative equivalence.
-- total

/-! ## Tags of operations not declared in this module -/
