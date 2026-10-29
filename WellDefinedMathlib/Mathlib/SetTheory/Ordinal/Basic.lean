module

public import Mathlib.SetTheory.Ordinal.Basic
import all Mathlib.SetTheory.Ordinal.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
public import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
public import WellDefinedMathlib.Mathlib.Data.Finset.Prod
public import WellDefinedMathlib.Mathlib.Data.Fintype.Card
public import WellDefinedMathlib.Mathlib.Data.Nat.Bits
public import WellDefinedMathlib.Mathlib.Data.PNat.Notation
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Defs

/-!
# Well-definedness tags for `Mathlib.SetTheory.Ordinal.Basic`

Mirror of `Mathlib.SetTheory.Ordinal.Basic` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.SetTheory.Ordinal.Basic`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance Ordinal.isEquivalent.{u_1} : Setoid WellOrder

--| def Ordinal.{u} : Type (u + 1)
--|   `Ordinal.{u}` is the type of well orders in `Type u`, up to order isomorphism.
-- total

--| def Ordinal.type.{u} {α : Type u} (r : α → α → Prop) [wo : IsWellOrder α r] : Ordinal.{u}
--|   The order type of a well order is an ordinal.
-- The order type of the empty order is `0`: an honest value.
-- total

--| instance Ordinal.zero.{u_1} : Zero Ordinal.{u_1}

--| instance Ordinal.one.{u_1} : One Ordinal.{u_1}

--| def Ordinal.liftOnWellOrder.{v, u_1} {δ : Sort v} (o : Ordinal.{u_1})
--|    (f : (α : Type u_1) → [inst : LinearOrder α] → [WellFoundedLT α] → δ)
--|    (c :
--|      ∀ (α : Type u_1) [inst : LinearOrder α] [inst_1 : WellFoundedLT α] (β : Type u_1)
--|        [inst_2 : LinearOrder β] [inst_3 : WellFoundedLT β],
--|        ((Ordinal.type fun x1 x2 ↦ x1 < x2) = Ordinal.type fun x1 x2 ↦ x1 < x2) →
--|          f α = f β) :
--|    δ
--|   To define a function on ordinals, it suffices to define them on order types of well-orders.
--|
--|   Since `LinearOrder` is data-carrying, `liftOnWellOrder_type` is not a definitional equality,
--|   unlike `Quotient.liftOn_mk` which is always def-eq.
-- total

--| instance Ordinal.partialOrder.{u_1} : PartialOrder Ordinal.{u_1}

--| instance Ordinal.instLinearOrder.{u_1} : LinearOrder Ordinal.{u_1}

--| instance Ordinal.instOrderBot.{u_1} : OrderBot Ordinal.{u_1}

--| def Ordinal.typein.{u} {α : Type u} (r : α → α → Prop) [IsWellOrder α r] :
--|    PrincipalSeg r fun x1 x2 ↦ x1 < x2
--|   The order type of an element inside a well order.
--|
--|   This is registered as a principal segment embedding into the ordinals, with top `type r`.
-- total

--| def Ordinal.enum.{u} {α : Type u} (r : α → α → Prop) [IsWellOrder α r] :
--|    (fun x1 x2 ↦ x1 < x2) ≃r r
--|   A well order `r` is order-isomorphic to the set of ordinals smaller than `type r`. `enum r ⟨o,
--|   h⟩` is the `o`-th element of `α` ordered by `r`.
--|
--|   That is, `enum` maps an initial segment of the ordinals, those less than the order type of
--|   `r`, to the elements of `α`.
-- total

--| instance Ordinal.wellFoundedRelation.{u_1} : WellFoundedRelation Ordinal.{u_1}

--| instance Ordinal.instConditionallyCompleteLinearOrderBot.{u_1} :
--|    ConditionallyCompleteLinearOrderBot Ordinal.{u_1}

--| def Ordinal.card.{u_1} : Ordinal.{u_1} → Cardinal.{u_1}
--|   The cardinal of an ordinal is the cardinality of any type on which a relation with that order
--|   type is defined.
-- total

--| def Ordinal.lift.{u, v} (o : Ordinal.{v}) : Ordinal.{max v u}
--|   The universe lift operation for ordinals, which embeds `Ordinal.{u}` as a proper initial
--|   segment of `Ordinal.{v}` for `v > u`. For the initial segment version, see `liftInitialSeg`.
-- total

--| abbrev Ordinal.ToType.{u} (o : Ordinal.{u}) : Type u
--|   A "canonical" type order-isomorphic to the ordinal `o`, living in the same universe. It is
--|   defined as `Shrink (Iio o)`, which shrinks `Iio o : Type (u + 1)` down to `Type u` through the
--|   axiom of choice; in particular, it has no useful def-eqs.
--|
--|   Use this over `Iio o` only when it is paramount to have a `Type u` rather than a `Type (u +
--|   1)`, and convert using
--|
--|   …
-- total

--| instance hasWellFounded_toType.{u_1} (o : Ordinal.{u_1}) : WellFoundedRelation o.ToType

--| instance Ordinal.instSuccOrderToType.{u_1} (o : Ordinal.{u_1}) : SuccOrder o.ToType

--| def Ordinal.ToType.mk.{u_1} {o : Ordinal.{u_1}} : ↑(Set.Iio o) ≃o o.ToType
--|   The order isomorphism between ordinals less than `o` and `o.ToType`.
-- total

--| abbrev Ordinal.ToType.toOrd.{u_1} {o : Ordinal.{u_1}} (α : o.ToType) : ↑(Set.Iio o)
--|   Convert an element of `o.ToType` to the corresponding element of `Iio o`.
-- total

--| instance Ordinal.instCoeToTypeElemIio.{u_1} (o : Ordinal.{u_1}) : Coe o.ToType ↑(Set.Iio o)

--| instance Ordinal.instCoeOutToType.{u_1} (o : Ordinal.{u_1}) : CoeOut o.ToType Ordinal.{u_1}

--| def Ordinal.initialSegToType.{u_1} {α β : Ordinal.{u_1}} (h : α ≤ β) :
--|    α.ToType ≤i β.ToType
--|   Given two ordinals `α ≤ β`, then `initialSegToType α β` is the initial segment embedding of
--|   `α.ToType` into `β.ToType`.
-- skip: deprecated (since 2026-04-12)

--| def Ordinal.principalSegToType.{u_1} {α β : Ordinal.{u_1}} (h : α < β) :
--|    α.ToType <i β.ToType
--|   Given two ordinals `α < β`, then `principalSegToType α β` is the principal segment embedding
--|   of `α.ToType` into `β.ToType`.
-- skip: deprecated (since 2026-04-12)

--| def Ordinal.toTypeOrderBot.{u_1} {o : Ordinal.{u_1}} (ho : o ≠ 0) : OrderBot o.ToType
--|   `o.ToType` is an `OrderBot` whenever `o ≠ 0`.
-- skip: deprecated (since 2026-04-12)

--| def Ordinal.liftInitialSeg.{u, v} : Ordinal.{v} ≤i Ordinal.{max u v}
--|   Initial segment version of the lift operation on ordinals, embedding `Ordinal.{u}` in
--|   `Ordinal.{v}` as an initial segment when `u ≤ v`.
-- total

--| def Ordinal.omega0.{u} : Ordinal.{u}
--|   `ω` is the first infinite ordinal, defined as the order type of `ℕ`.
--|
--|   Conventions for notations in identifiers:
--|
--|   * The recommended spelling of `ω` in identifiers is `omega0`.
-- total

--| instance Ordinal.add.{u} : Add Ordinal.{u}

--| instance Ordinal.addMonoidWithOne.{u} : AddMonoidWithOne Ordinal.{u}

--| instance Ordinal.instSuccOrder.{u} : SuccOrder Ordinal.{u}

--| instance Ordinal.instSuccAddOrder.{u_1} : SuccAddOrder Ordinal.{u_1}

--| instance Ordinal.uniqueIioOne.{u_1} : Unique ↑(Set.Iio 1)

--| instance Ordinal.uniqueToTypeOne.{u_1} : Unique (Ordinal.ToType 1)

--| def Cardinal.ord.{u} (c : Cardinal.{u}) : Ordinal.{u}
--|   The ordinal corresponding to a cardinal `c` is the least ordinal whose cardinal is `c`.
-- total

--| def Cardinal.gciOrdCard.{u_1} : GaloisCoinsertion Cardinal.ord Ordinal.card
--|   Galois coinsertion between `Cardinal.ord` and `Ordinal.card`.
-- total

/-! ## Tags of operations not declared in this module -/
