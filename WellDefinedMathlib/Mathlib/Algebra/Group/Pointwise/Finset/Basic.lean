module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import all Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import WellDefinedMathlib.Mathlib.Data.Finset.Max
public import WellDefinedMathlib.Mathlib.Data.Finset.Preimage
public import WellDefinedMathlib.Mathlib.Data.Finset.Prod

/-!
# Well-definedness tags for `Mathlib.Algebra.Group.Pointwise.Finset.Basic`

Mirror of `Mathlib.Algebra.Group.Pointwise.Finset.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Algebra.Group.Pointwise.Finset.Basic`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.one.{u_2} {α : Type u_2} [One α] : One (Finset α)
--|   The finset `1 : Finset α` is defined as `{1}` in scope `Pointwise`.
-- total

--| def Finset.zero.{u_2} {α : Type u_2} [Zero α] : Zero (Finset α)
--|   The finset `0 : Finset α` is defined as `{0}` in scope `Pointwise`.
-- total

--| def Finset.singletonOneHom.{u_2} {α : Type u_2} [One α] : OneHom α (Finset α)
--|   The singleton operation as a `OneHom`.
-- total

--| def Finset.singletonZeroHom.{u_2} {α : Type u_2} [Zero α] : ZeroHom α (Finset α)
--|   The singleton operation as a `ZeroHom`.
-- total

--| def Finset.imageOneHom.{u_1, u_2, u_3} {F : Type u_1} {α : Type u_2} {β : Type u_3}
--|    [One α] [DecidableEq β] [One β] [FunLike F α β] [OneHomClass F α β] (f : F) :
--|    OneHom (Finset α) (Finset β)
--|   Lift a `OneHom` to `Finset` via `image`.
-- total

--| def Finset.imageZeroHom.{u_1, u_2, u_3} {F : Type u_1} {α : Type u_2} {β : Type u_3}
--|    [Zero α] [DecidableEq β] [Zero β] [FunLike F α β] [ZeroHomClass F α β] (f : F) :
--|    ZeroHom (Finset α) (Finset β)
--|   Lift a `ZeroHom` to `Finset` via `image`
-- total

--| def Finset.inv.{u_2} {α : Type u_2} [DecidableEq α] [Inv α] : Inv (Finset α)
--|   The pointwise inversion of finset `s⁻¹` is defined as `{x⁻¹ | x ∈ s}` in scope `Pointwise`.
-- total

--| def Finset.neg.{u_2} {α : Type u_2} [DecidableEq α] [Neg α] : Neg (Finset α)
--|   The pointwise negation of finset `-s` is defined as `{-x | x ∈ s}` in scope `Pointwise`.
-- total

--| def Finset.mul.{u_2} {α : Type u_2} [DecidableEq α] [Mul α] : Mul (Finset α)
--|   The pointwise multiplication of finsets `s * t` and `t` is defined as `{x * y | x ∈ s, y ∈ t}`
--|   in scope `Pointwise`.
-- total

--| def Finset.add.{u_2} {α : Type u_2} [DecidableEq α] [Add α] : Add (Finset α)
--|   The pointwise addition of finsets `s + t` is defined as `{x + y | x ∈ s, y ∈ t}` in scope
--|   `Pointwise`.
-- total

--| def Finset.singletonMulHom.{u_2} {α : Type u_2} [DecidableEq α] [Mul α] : α →ₙ* Finset α
--|   The singleton operation as a `MulHom`.
-- total

--| def Finset.singletonAddHom.{u_2} {α : Type u_2} [DecidableEq α] [Add α] : α →ₙ+ Finset α
--|   The singleton operation as an `AddHom`.
-- total

--| def Finset.imageMulHom.{u_1, u_2, u_3} {F : Type u_1} {α : Type u_2} {β : Type u_3}
--|    [DecidableEq α] [Mul α] [Mul β] [FunLike F α β] [MulHomClass F α β] (f : F)
--|    [DecidableEq β] : Finset α →ₙ* Finset β
--|   Lift a `MulHom` to `Finset` via `image`.
-- total

--| def Finset.imageAddHom.{u_1, u_2, u_3} {F : Type u_1} {α : Type u_2} {β : Type u_3}
--|    [DecidableEq α] [Add α] [Add β] [FunLike F α β] [AddHomClass F α β] (f : F)
--|    [DecidableEq β] : Finset α →ₙ+ Finset β
--|   Lift an `AddHom` to `Finset` via `image`
-- total

--| def Finset.div.{u_2} {α : Type u_2} [DecidableEq α] [Div α] : Div (Finset α)
--|   The pointwise division of finsets `s / t` is defined as `{x / y | x ∈ s, y ∈ t}` in locale
--|   `Pointwise`.
-- total

--| def Finset.sub.{u_2} {α : Type u_2} [DecidableEq α] [Sub α] : Sub (Finset α)
--|   The pointwise subtraction of finsets `s - t` is defined as `{x - y | x ∈ s, y ∈ t}` in scope
--|   `Pointwise`.
-- total

--| def Finset.npow.{u_2} {α : Type u_2} [DecidableEq α] [One α] [Mul α] : Pow (Finset α) ℕ
--|   Repeated pointwise multiplication (not the same as pointwise repeated multiplication!) of a
--|   `Finset`. See note [pointwise nat action].
-- total

--| def Finset.nsmul.{u_2} {α : Type u_2} [DecidableEq α] [Zero α] [Add α] : SMul ℕ (Finset α)
--|   Repeated pointwise addition (not the same as pointwise repeated addition!) of a `Finset`. See
--|   note [pointwise nat action].
-- total

--| def Finset.zpow.{u_2} {α : Type u_2} [DecidableEq α] [One α] [Mul α] [Inv α] :
--|    Pow (Finset α) ℤ
--|   Repeated pointwise multiplication/division (not the same as pointwise repeated
--|   multiplication/division!) of a `Finset`. See note [pointwise nat action].
-- total

--| def Finset.zsmul.{u_2} {α : Type u_2} [DecidableEq α] [Zero α] [Add α] [Neg α] :
--|    SMul ℤ (Finset α)
--|   Repeated pointwise addition/subtraction (not the same as pointwise repeated
--|   addition/subtraction!) of a `Finset`. See note [pointwise nat action].
-- total

--| def Finset.semigroup.{u_2} {α : Type u_2} [DecidableEq α] [Semigroup α] :
--|    Semigroup (Finset α)
--|   `Finset α` is a `Semigroup` under pointwise operations if `α` is.
-- total

--| def Finset.addSemigroup.{u_2} {α : Type u_2} [DecidableEq α] [AddSemigroup α] :
--|    AddSemigroup (Finset α)
--|   `Finset α` is an `AddSemigroup` under pointwise operations if `α` is.
-- total

--| def Finset.commSemigroup.{u_2} {α : Type u_2} [DecidableEq α] [CommSemigroup α] :
--|    CommSemigroup (Finset α)
--|   `Finset α` is a `CommSemigroup` under pointwise operations if `α` is.
-- total

--| def Finset.addCommSemigroup.{u_2} {α : Type u_2} [DecidableEq α] [AddCommSemigroup α] :
--|    AddCommSemigroup (Finset α)
--|   `Finset α` is an `AddCommSemigroup` under pointwise operations if `α` is.
-- total

--| def Finset.mulOneClass.{u_2} {α : Type u_2} [DecidableEq α] [MulOneClass α] :
--|    MulOneClass (Finset α)
--|   `Finset α` is a `MulOneClass` under pointwise operations if `α` is.
-- total

--| def Finset.addZeroClass.{u_2} {α : Type u_2} [DecidableEq α] [AddZeroClass α] :
--|    AddZeroClass (Finset α)
--|   `Finset α` is an `AddZeroClass` under pointwise operations if `α` is.
-- total

--| def Finset.singletonMonoidHom.{u_2} {α : Type u_2} [DecidableEq α] [MulOneClass α] :
--|    α →* Finset α
--|   The singleton operation as a `MonoidHom`.
-- total

--| def Finset.singletonAddMonoidHom.{u_2} {α : Type u_2} [DecidableEq α] [AddZeroClass α] :
--|    α →+ Finset α
--|   The singleton operation as an `AddMonoidHom`.
-- total

--| def Finset.coeMonoidHom.{u_2} {α : Type u_2} [DecidableEq α] [MulOneClass α] :
--|    Finset α →* Set α
--|   The coercion from `Finset` to `Set` as a `MonoidHom`.
-- total

--| def Finset.coeAddMonoidHom.{u_2} {α : Type u_2} [DecidableEq α] [AddZeroClass α] :
--|    Finset α →+ Set α
--|   The coercion from `Finset` to `set` as an `AddMonoidHom`.
-- total

--| def Finset.imageMonoidHom.{u_1, u_2, u_3} {F : Type u_1} {α : Type u_2} {β : Type u_3}
--|    [DecidableEq α] [DecidableEq β] [MulOneClass α] [MulOneClass β] [FunLike F α β]
--|    [MonoidHomClass F α β] (f : F) : Finset α →* Finset β
--|   Lift a `MonoidHom` to `Finset` via `image`.
-- total

--| def Finset.imageAddMonoidHom.{u_1, u_2, u_3} {F : Type u_1} {α : Type u_2} {β : Type u_3}
--|    [DecidableEq α] [DecidableEq β] [AddZeroClass α] [AddZeroClass β] [FunLike F α β]
--|    [AddMonoidHomClass F α β] (f : F) : Finset α →+ Finset β
--|   Lift an `add_monoid_hom` to `Finset` via `image`
-- total

--| def Finset.monoid.{u_2} {α : Type u_2} [DecidableEq α] [Monoid α] : Monoid (Finset α)
--|   `Finset α` is a `Monoid` under pointwise operations if `α` is.
-- total

--| def Finset.addMonoid.{u_2} {α : Type u_2} [DecidableEq α] [AddMonoid α] :
--|    AddMonoid (Finset α)
--|   `Finset α` is an `AddMonoid` under pointwise operations if `α` is.
-- total

--| def Finset.commMonoid.{u_2} {α : Type u_2} [DecidableEq α] [CommMonoid α] :
--|    CommMonoid (Finset α)
--|   `Finset α` is a `CommMonoid` under pointwise operations if `α` is.
-- total

--| def Finset.addCommMonoid.{u_2} {α : Type u_2} [DecidableEq α] [AddCommMonoid α] :
--|    AddCommMonoid (Finset α)
--|   `Finset α` is an `AddCommMonoid` under pointwise operations if `α` is.
-- total

--| def Finset.divisionMonoid.{u_2} {α : Type u_2} [DecidableEq α] [DivisionMonoid α] :
--|    DivisionMonoid (Finset α)
--|   `Finset α` is a division monoid under pointwise operations if `α` is.
-- total

--| def Finset.subtractionMonoid.{u_2} {α : Type u_2} [DecidableEq α] [SubtractionMonoid α] :
--|    SubtractionMonoid (Finset α)
--|   `Finset α` is a subtraction monoid under pointwise operations if `α` is.
-- total

--| def Finset.divisionCommMonoid.{u_2} {α : Type u_2} [DecidableEq α]
--|    [DivisionCommMonoid α] : DivisionCommMonoid (Finset α)
--|   `Finset α` is a commutative division monoid under pointwise operations if `α` is.
-- total

--| def Finset.subtractionCommMonoid.{u_2} {α : Type u_2} [DecidableEq α]
--|    [SubtractionCommMonoid α] : SubtractionCommMonoid (Finset α)
--|   `Finset α` is a commutative subtraction monoid under pointwise operations if `α` is.
-- total

--| instance Set.instFintypeOne.{u_2} {α : Type u_2} [One α] : Fintype ↑1

--| instance Set.instFintypeZero.{u_2} {α : Type u_2} [Zero α] : Fintype ↑0

/-! ## Tags of operations not declared in this module -/
