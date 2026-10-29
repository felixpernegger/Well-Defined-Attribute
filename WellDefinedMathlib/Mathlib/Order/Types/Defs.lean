module

public import Mathlib.Order.Types.Defs
import all Mathlib.Order.Types.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Set.Operations
public import WellDefinedMathlib.Mathlib.Logic.Embedding.Basic

/-!
# Well-definedness tags for `Mathlib.Order.Types.Defs`

Mirror of `Mathlib.Order.Types.Defs` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Order.Types.Defs`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def OrderType.instSetoid.{u_1} : Setoid LinOrd
--|   Equivalence relation on linear orders on arbitrary types in universe `u`, given by order
--|   isomorphism.
-- total

--| def OrderType.{u} : Type (u + 1)
--|   `OrderType.{u}` is the type of linear orders in `Type u`, up to order isomorphism.
-- total

--| def OrderType.ToType.{u} (o : OrderType.{u}) : Type u
--|   A "canonical" type order-isomorphic to the order type `o`, living in the same universe. This
--|   is defined through the axiom of choice.
-- total

--| instance OrderType.instLinearOrderToType.{u_1} (o : OrderType.{u_1}) : LinearOrder o.ToType

--| def OrderType.type.{u} (α : Type u) [LinearOrder α] : OrderType.{u}
--|   The order type of the linear order on `α`.
-- `type α = 0` for empty `α` is the honest order type of the empty order.
-- total

--| instance OrderType.instZero.{u_1} : Zero OrderType.{u_1}

--| instance OrderType.instOne.{u_1} : One OrderType.{u_1}

--| def OrderType.liftOn.{v, u_1} {δ : Sort v} (o : OrderType.{u_1})
--|    (f : (α : Type u_1) → [LinearOrder α] → δ)
--|    (c :
--|      ∀ (α : Type u_1) [inst : LinearOrder α] (β : Type u_1) [inst_1 : LinearOrder β],
--|        OrderType.type α = OrderType.type β → f α = f β) :
--|    δ
--|   To define a function on `OrderType`, it suffices to define it on all linear orders.
-- total

--| def OrderType.liftOn₂.{v, u_1, u_2} {δ : Sort v} (o₁ : OrderType.{u_1})
--|    (o₂ : OrderType.{u_2})
--|    (f : (α : Type u_1) → [LinearOrder α] → (β : Type u_2) → [LinearOrder β] → δ)
--|    (c :
--|      ∀ (α₁ : Type u_1) [inst : LinearOrder α₁] (β₁ : Type u_2)
--|        [inst_1 : LinearOrder β₁] (α₂ : Type u_1) [inst_2 : LinearOrder α₂]
--|        (β₂ : Type u_2) [inst_3 : LinearOrder β₂],
--|        OrderType.type α₁ = OrderType.type α₂ →
--|          OrderType.type β₁ = OrderType.type β₂ → f α₁ β₁ = f α₂ β₂) :
--|    δ
--|   `Quotient.liftOn₂` specialized to `OrderType`.
-- total

--| instance OrderType.instPreorder.{u_1} : Preorder OrderType.{u_1}

--| instance OrderType.instOrderBot.{u_1} : OrderBot OrderType.{u_1}

--| def OrderType.lift.{u, v} (o : OrderType.{v}) : OrderType.{max v u}
--|   The universe lift operation on order types. You can specify the universes explicitly with
--|   `lift.{u, v} : OrderType.{v} → OrderType.{max v u}`
-- total

--| def OrderType.omega0.{u_1} : OrderType.{u_1}
--|   `ω` is the first infinite order type, defined as the order type of `ℕ`.
--|
--|   Conventions for notations in identifiers:
--|
--|   * The recommended spelling of `ω` in identifiers is `omega0`.
-- total

/-! ## Tags of operations not declared in this module -/
