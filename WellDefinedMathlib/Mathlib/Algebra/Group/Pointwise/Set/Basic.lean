module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
import all Mathlib.Algebra.Group.Pointwise.Set.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Prod
public import WellDefinedMathlib.Mathlib.Order.Lex
public import WellDefinedMathlib.Mathlib.Order.SymmDiff

/-!
# Well-definedness tags for `Mathlib.Algebra.Group.Pointwise.Set.Basic`

Mirror of `Mathlib.Algebra.Group.Pointwise.Set.Basic` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Algebra.Group.Pointwise.Set.Basic`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def LibraryNote.pointwise_nat_action : Batteries.Util.LibraryNote
--|   Pointwise monoids (`Set`, `Finset`, `Filter`) have derived pointwise actions of the form `SMul
--|   α β → SMul α (Set β)`. When `α` is `ℕ` or `ℤ`, this action conflicts with the nat or int
--|   action coming from `Set β` being a `Monoid` or `DivInvMonoid`. For example, `2 • {a, b}` can
--|   both be `{2 • a, 2 • b}` (pointwise action, pointwise repeated addition, `Set.smulSet`) and
--|   `{a + a, a + b, b + a, b + b}` (nat or int action, repeated pointwise addition, `Set.NSMul`).
--|
--|   Because the pointwise action can easily be spelled out in such cases, we give higher priority
--|   to the nat and int actions.
-- total

--| def Set.one.{u_2} {α : Type u_2} [One α] : One (Set α)
--|   The set `1 : Set α` is defined as `{1}` in scope `Pointwise`.
-- total

--| def Set.zero.{u_2} {α : Type u_2} [Zero α] : Zero (Set α)
--|   The set `0 : Set α` is defined as `{0}` in scope `Pointwise`.
-- total

--| def Set.singletonOneHom.{u_2} {α : Type u_2} [One α] : OneHom α (Set α)
--|   The singleton operation as a `OneHom`.
-- total

--| def Set.singletonZeroHom.{u_2} {α : Type u_2} [Zero α] : ZeroHom α (Set α)
--|   The singleton operation as a `ZeroHom`.
-- total

--| def Set.inv.{u_2} {α : Type u_2} [Inv α] : Inv (Set α)
--|   The pointwise inversion of set `s⁻¹` is defined as `{x | x⁻¹ ∈ s}` in scope `Pointwise`. It is
--|   equal to `{x⁻¹ | x ∈ s}`, see `Set.image_inv_eq_inv`.
-- total

--| def Set.neg.{u_2} {α : Type u_2} [Neg α] : Neg (Set α)
--|   The pointwise negation of set `-s` is defined as `{x | -x ∈ s}` in scope `Pointwise`. It is
--|   equal to `{-x | x ∈ s}`, see `Set.image_neg_eq_neg`.
-- total

--| instance Set.involutiveInv.{u_2} {α : Type u_2} [InvolutiveInv α] : InvolutiveInv (Set α)

--| instance Set.involutiveNeg.{u_2} {α : Type u_2} [InvolutiveNeg α] : InvolutiveNeg (Set α)

--| def Set.mul.{u_2} {α : Type u_2} [Mul α] : Mul (Set α)
--|   The pointwise multiplication of sets `s * t` and `t` is defined as `{x * y | x ∈ s, y ∈ t}` in
--|   scope `Pointwise`.
-- total

--| def Set.add.{u_2} {α : Type u_2} [Add α] : Add (Set α)
--|   The pointwise addition of sets `s + t` is defined as `{x + y | x ∈ s, y ∈ t}` in locale
--|   `Pointwise`.
-- total

--| def Set.singletonMulHom.{u_2} {α : Type u_2} [Mul α] : α →ₙ* Set α
--|   The singleton operation as a `MulHom`.
-- total

--| def Set.singletonAddHom.{u_2} {α : Type u_2} [Add α] : α →ₙ+ Set α
--|   The singleton operation as an `AddHom`.
-- total

--| def Set.div.{u_2} {α : Type u_2} [Div α] : Div (Set α)
--|   The pointwise division of sets `s / t` is defined as `{x / y | x ∈ s, y ∈ t}` in locale
--|   `Pointwise`.
-- total

--| def Set.sub.{u_2} {α : Type u_2} [Sub α] : Sub (Set α)
--|   The pointwise subtraction of sets `s - t` is defined as `{x - y | x ∈ s, y ∈ t}` in locale
--|   `Pointwise`.
-- total

--| def Set.NPow.{u_2} {α : Type u_2} [One α] [Mul α] : Pow (Set α) ℕ
--|   Repeated pointwise multiplication (not the same as pointwise repeated multiplication!) of a
--|   `Set`. See note [pointwise nat action].
-- total

--| def Set.NSMul.{u_2} {α : Type u_2} [Zero α] [Add α] : SMul ℕ (Set α)
--|   Repeated pointwise addition (not the same as pointwise repeated addition!) of a `Set`. See
--|   note [pointwise nat action].
-- total

--| def Set.ZPow.{u_2} {α : Type u_2} [One α] [Mul α] [Inv α] : Pow (Set α) ℤ
--|   Repeated pointwise multiplication/division (not the same as pointwise repeated
--|   multiplication/division!) of a `Set`. See note [pointwise nat action].
-- total

--| def Set.ZSMul.{u_2} {α : Type u_2} [Zero α] [Add α] [Neg α] : SMul ℤ (Set α)
--|   Repeated pointwise addition/subtraction (not the same as pointwise repeated
--|   addition/subtraction!) of a `Set`. See note [pointwise nat action].
-- total

--| def Set.semigroup.{u_2} {α : Type u_2} [Semigroup α] : Semigroup (Set α)
--|   `Set α` is a `Semigroup` under pointwise operations if `α` is.
-- total

--| def Set.addSemigroup.{u_2} {α : Type u_2} [AddSemigroup α] : AddSemigroup (Set α)
--|   `Set α` is an `AddSemigroup` under pointwise operations if `α` is.
-- total

--| def Set.commSemigroup.{u_2} {α : Type u_2} [CommSemigroup α] : CommSemigroup (Set α)
--|   `Set α` is a `CommSemigroup` under pointwise operations if `α` is.
-- total

--| def Set.addCommSemigroup.{u_2} {α : Type u_2} [AddCommSemigroup α] :
--|    AddCommSemigroup (Set α)
--|   `Set α` is an `AddCommSemigroup` under pointwise operations if `α` is.
-- total

--| def Set.mulOneClass.{u_2} {α : Type u_2} [MulOneClass α] : MulOneClass (Set α)
--|   `Set α` is a `MulOneClass` under pointwise operations if `α` is.
-- total

--| def Set.addZeroClass.{u_2} {α : Type u_2} [AddZeroClass α] : AddZeroClass (Set α)
--|   `Set α` is an `AddZeroClass` under pointwise operations if `α` is.
-- total

--| def Set.singletonMonoidHom.{u_2} {α : Type u_2} [MulOneClass α] : α →* Set α
--|   The singleton operation as a `MonoidHom`.
-- total

--| def Set.singletonAddMonoidHom.{u_2} {α : Type u_2} [AddZeroClass α] : α →+ Set α
--|   The singleton operation as an `AddMonoidHom`.
-- total

--| def Set.monoid.{u_2} {α : Type u_2} [Monoid α] : Monoid (Set α)
--|   `Set α` is a `Monoid` under pointwise operations if `α` is.
-- total

--| def Set.addMonoid.{u_2} {α : Type u_2} [AddMonoid α] : AddMonoid (Set α)
--|   `Set α` is an `AddMonoid` under pointwise operations if `α` is.
-- total

--| def Set.commMonoid.{u_2} {α : Type u_2} [CommMonoid α] : CommMonoid (Set α)
--|   `Set α` is a `CommMonoid` under pointwise operations if `α` is.
-- total

--| def Set.addCommMonoid.{u_2} {α : Type u_2} [AddCommMonoid α] : AddCommMonoid (Set α)
--|   `Set α` is an `AddCommMonoid` under pointwise operations if `α` is.
-- total

--| def Set.divisionMonoid.{u_2} {α : Type u_2} [DivisionMonoid α] : DivisionMonoid (Set α)
--|   `Set α` is a division monoid under pointwise operations if `α` is.
-- total

--| def Set.subtractionMonoid.{u_2} {α : Type u_2} [SubtractionMonoid α] :
--|    SubtractionMonoid (Set α)
--|   `Set α` is a subtraction monoid under pointwise operations if `α` is.
-- total

--| def Set.divisionCommMonoid.{u_2} {α : Type u_2} [DivisionCommMonoid α] :
--|    DivisionCommMonoid (Set α)
--|   `Set α` is a commutative division monoid under pointwise operations if `α` is.
-- total

--| def Set.subtractionCommMonoid.{u_2} {α : Type u_2} [SubtractionCommMonoid α] :
--|    SubtractionCommMonoid (Set α)
--|   `Set α` is a commutative subtraction monoid under pointwise operations if `α` is.
-- total

/-! ## Tags of operations not declared in this module -/
