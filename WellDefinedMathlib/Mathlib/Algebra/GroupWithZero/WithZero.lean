module

public import Mathlib.Algebra.GroupWithZero.WithZero
import all Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Equiv.Defs
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.GroupWithZero.WithZero`

Mirror of `Mathlib.Algebra.GroupWithZero.WithZero` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Algebra.GroupWithZero.WithZero`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance WithZero.one.{u_1} {α : Type u_1} [One α] : One (WithZero α)

--| instance WithZero.instMulZeroClass.{u_1} {α : Type u_1} [Mul α] : MulZeroClass (WithZero α)

--| instance WithZero.instSemigroupWithZero.{u_1} {α : Type u_1} [Semigroup α] :
--|    SemigroupWithZero (WithZero α)

--| instance WithZero.instCommSemigroup.{u_1} {α : Type u_1} [CommSemigroup α] :
--|    CommSemigroup (WithZero α)

--| instance WithZero.instMulZeroOneClass.{u_1} {α : Type u_1} [MulOneClass α] :
--|    MulZeroOneClass (WithZero α)

--| def WithZero.coeMonoidHom.{u_1} {α : Type u_1} [MulOneClass α] : α →* WithZero α
--|   Coercion as a monoid hom.
-- total

--| def WithZero.lift'.{u_1, u_2} {α : Type u_1} {β : Type u_2} [MulOneClass α]
--|    [MulZeroOneClass β] : (α →* β) ≃ (WithZero α →*₀ β)
--|   The (multiplicative) universal property of `WithZero`.
-- total

--| def WithZero.map'.{u_1, u_2} {α : Type u_1} {β : Type u_2} [MulOneClass α] [MulOneClass β]
--|    (f : α →* β) : WithZero α →*₀ WithZero β
--|   The `MonoidWithZero` homomorphism `WithZero α →* WithZero β` induced by a monoid homomorphism
--|   `f : α →* β`.
-- total

--| instance WithZero.pow.{u_1} {α : Type u_1} [One α] [Pow α ℕ] : Pow (WithZero α) ℕ

--| instance WithZero.instMonoidWithZero.{u_1} {α : Type u_1} [Monoid α] :
--|    MonoidWithZero (WithZero α)

--| instance WithZero.instCommMonoidWithZero.{u_1} {α : Type u_1} [CommMonoid α] :
--|    CommMonoidWithZero (WithZero α)

--| instance WithZero.inv.{u_1} {α : Type u_1} [Inv α] : Inv (WithZero α)

--| instance WithZero.invOneClass.{u_1} {α : Type u_1} [InvOneClass α] : InvOneClass (WithZero α)

--| instance WithZero.div.{u_1} {α : Type u_1} [Div α] : Div (WithZero α)

--| instance WithZero.instPowInt.{u_1} {α : Type u_1} [One α] [Pow α ℤ] : Pow (WithZero α) ℤ

--| instance WithZero.instDivInvMonoid.{u_1} {α : Type u_1} [DivInvMonoid α] :
--|    DivInvMonoid (WithZero α)

--| instance WithZero.instDivInvOneMonoid.{u_1} {α : Type u_1} [DivInvOneMonoid α] :
--|    DivInvOneMonoid (WithZero α)

--| instance WithZero.instInvolutiveInv.{u_1} {α : Type u_1} [InvolutiveInv α] :
--|    InvolutiveInv (WithZero α)

--| instance WithZero.instDivisionMonoid.{u_1} {α : Type u_1} [DivisionMonoid α] :
--|    DivisionMonoid (WithZero α)

--| instance WithZero.instDivisionCommMonoid.{u_1} {α : Type u_1} [DivisionCommMonoid α] :
--|    DivisionCommMonoid (WithZero α)

--| instance WithZero.instGroupWithZero.{u_1} {α : Type u_1} [Group α] : GroupWithZero (WithZero α)

--| def WithZero.unitsWithZeroEquiv.{u_1} {α : Type u_1} [Group α] : (WithZero α)ˣ ≃* α
--|   Any group is isomorphic to the units of itself adjoined with `0`.
-- total

--| def WithZero.withZeroUnitsEquiv.{u_4} {G : Type u_4} [GroupWithZero G]
--|    [DecidablePred fun a ↦ a = 0] : WithZero Gˣ ≃* G
--|   Any group with zero is isomorphic to adjoining `0` to the units of itself.
-- total

--| def MulEquiv.withZero.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Group α] [Group β] :
--|    α ≃* β ≃ (WithZero α ≃* WithZero β)
--|   A version of `Equiv.optionCongr` for `WithZero`.
-- total

--| abbrev MulEquiv.unzero.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Group α] [Group β]
--|    (e : WithZero α ≃* WithZero β) : α ≃* β
--|   The inverse of `MulEquiv.withZero`.
-- total

--| instance WithZero.instCommGroupWithZero.{u_1} {α : Type u_1} [CommGroup α] :
--|    CommGroupWithZero (WithZero α)

--| instance WithZero.instAddMonoidWithOne.{u_1} {α : Type u_1} [AddMonoidWithOne α] :
--|    AddMonoidWithOne (WithZero α)

--| def WithZero.exp.{u_4} {M : Type u_4} (a : M) : WithZero (Multiplicative M)
--|   The exponential map as a function `M → Mᵐ⁰`.
-- total

--| def WithZero.expRecOn.{u_4, u_6} {M : Type u_4}
--|    {motive : WithZero (Multiplicative M) → Sort u_6} (x : WithZero (Multiplicative M))
--|    (zero : motive 0) (exp : (a : M) → motive (WithZero.exp a)) : motive x
--|   Recursion principle for `Mᵐ⁰`. To construct predicate for all elements of `Mᵐ⁰`, it is enough
--|   to construct its value at `0` and its value at `exp a` for all `a : M`.
-- total

--| def WithZero.log.{u_4} {M : Type u_4} [AddMonoid M] (x : WithZero (Multiplicative M)) : M
--|   The logarithm as a function `Mᵐ⁰ → M` with junk value `log 0 = 0`.
declare_well_defined {M : Type*} [AddMonoid M] (x : WithZero (Multiplicative M)) :
    WithZero.log x if x ≠ 0

--| def WithZero.expEquiv.{u_5} {G : Type u_5} [AddGroup G] :
--|    G ≃ (WithZero (Multiplicative G))ˣ
--|   The exponential map as an equivalence between `G` and `(Gᵐ⁰)ˣ`.
-- total

--| def WithZero.logEquiv.{u_5} {G : Type u_5} [AddGroup G] :
--|    (WithZero (Multiplicative G))ˣ ≃ G
--|   The logarithm as an equivalence between `(Gᵐ⁰)ˣ` and `G`.
-- Defined on units, so `0` is excluded (unlike `WithZero.log`).
-- total

/-! ## Tags of operations not declared in this module -/
