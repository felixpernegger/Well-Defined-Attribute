module

public import Mathlib.Order.SuccPred.Basic
import all Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Order.SuccPred.Basic`

Mirror of `Mathlib.Order.SuccPred.Basic` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Order.SuccPred.Basic`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance instPredOrderOrderDualOfSuccOrder.{u_1} {α : Type u_1} [Preorder α] [SuccOrder α] :
--|    PredOrder αᵒᵈ

--| instance instSuccOrderOrderDualOfPredOrder.{u_1} {α : Type u_1} [Preorder α] [PredOrder α] :
--|    SuccOrder αᵒᵈ

--| def SuccOrder.ofSuccLeIff.{u_1} {α : Type u_1} [Preorder α] (succ : α → α)
--|    (hsucc_le_iff : ∀ {a b : α}, succ a ≤ b ↔ a < b) : SuccOrder α
--|   A constructor for `SuccOrder α` usable when `α` has no maximal element.
-- total

--| def PredOrder.ofPredLeIff.{u_1} {α : Type u_1} [Preorder α] (pred : α → α)
--|    (hpred_le_iff : ∀ {a b : α}, b ≤ pred a ↔ b < a) : PredOrder α
--|   A constructor for `PredOrder α` usable when `α` has no minimal element.
-- total

--| def SuccOrder.ofCore.{u_1} {α : Type u_1} [LinearOrder α] (succ : α → α)
--|    (hn : ∀ {a : α}, ¬IsMax a → ∀ (b : α), a < b ↔ succ a ≤ b)
--|    (hm : ∀ (a : α), IsMax a → succ a = a) : SuccOrder α
--|   A constructor for `SuccOrder α` for `α` a linear order.
-- total

--| def PredOrder.ofCore.{u_1} {α : Type u_1} [LinearOrder α] (pred : α → α)
--|    (hn : ∀ {a : α}, ¬IsMin a → ∀ (b : α), b < a ↔ b ≤ pred a)
--|    (hm : ∀ (a : α), IsMin a → pred a = a) : PredOrder α
--|   A constructor for `PredOrder α` for `α` a linear order.
-- total

--| def SuccOrder.ofLinearWellFoundedLT.{u_1} (α : Type u_1) [LinearOrder α]
--|    [WellFoundedLT α] : SuccOrder α
--|   A well-order is a `SuccOrder`.
-- total

--| def PredOrder.ofLinearWellFoundedGT.{u_1} (α : Type u_1) [LinearOrder α]
--|    [WellFoundedGT α] : PredOrder α
--|   A linear order with well-founded greater-than relation is a `PredOrder`.
-- total

--| def Order.succ.{u_1} {α : Type u_1} [Preorder α] [SuccOrder α] : α → α
--|   The successor of an element. If `a` is not maximal, then `succ a` is the least element greater
--|   than `a`. If `a` is maximal, then `succ a = a`.
-- Questionable: the docstring documents `succ a = a` for maximal `a` (e.g. `Fin.last`), a
-- clamp where no successor exists. Honest in `ℕ∞` (`⊤ + 1 = ⊤`), meaningless in `Fin n`.
declare_well_defined {α : Type*} [Preorder α] [SuccOrder α] (a : α) : Order.succ a if ¬IsMax a

--| def Order.pred.{u_1} {α : Type u_1} [Preorder α] [PredOrder α] : α → α
--|   The predecessor of an element. If `a` is not minimal, then `pred a` is the greatest element
--|   less than `a`. If `a` is minimal, then `pred a = a`.
-- Questionable: the docstring documents `pred a = a` for minimal `a` (e.g. `pred 0 = 0` in
-- `ℕ`), a clamp where no predecessor exists.
declare_well_defined {α : Type*} [Preorder α] [PredOrder α] (a : α) : Order.pred a if ¬IsMin a

--| instance WithBot.instPredOrder.{u_1} {α : Type u_1} [PartialOrder α] [PredOrder α]
--|    [(a : α) → Decidable (Order.pred a = a)] : PredOrder (WithBot α)

--| instance WithTop.instSuccOrder.{u_1} {α : Type u_1} [PartialOrder α] [SuccOrder α]
--|    [(a : α) → Decidable (Order.succ a = a)] : SuccOrder (WithTop α)

--| instance WithTop.instPredOrder.{u_1} {α : Type u_1} [Preorder α] [OrderTop α] [PredOrder α] :
--|    PredOrder (WithTop α)

--| instance WithBot.instSuccOrder.{u_1} {α : Type u_1} [Preorder α] [OrderBot α] [SuccOrder α] :
--|    SuccOrder (WithBot α)

--| abbrev SuccOrder.ofOrderIso.{u_3, u_4} {X : Type u_3} {Y : Type u_4} [Preorder X]
--|    [Preorder Y] [SuccOrder X] (f : X ≃o Y) : SuccOrder Y
--|   `SuccOrder` transfers across equivalences between orders.
-- total

--| abbrev PredOrder.ofOrderIso.{u_3, u_4} {X : Type u_3} {Y : Type u_4} [Preorder X]
--|    [Preorder Y] [PredOrder X] (f : X ≃o Y) : PredOrder Y
--|   `PredOrder` transfers across equivalences between orders.
-- total

--| instance Set.OrdConnected.predOrder.{u_3} {α : Type u_3} [PartialOrder α] {s : Set α}
--|    [s.OrdConnected] [PredOrder α] : PredOrder ↑s

--| instance Set.OrdConnected.succOrder.{u_3} {α : Type u_3} [PartialOrder α] {s : Set α}
--|    [s.OrdConnected] [SuccOrder α] : SuccOrder ↑s

/-! ## Tags of operations not declared in this module -/
