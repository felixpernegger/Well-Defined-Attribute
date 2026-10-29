module

public import Init.Data.Function
import all Init.Data.Function
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.GetLit

/-!
# Well-definedness tags for `Init.Data.Function`

Mirror of `Init.Data.Function` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Function`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Function.curry.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {φ : Sort u_3} :
--|    (α × β → φ) → α → β → φ
--|   Transforms a function from pairs into an equivalent two-parameter function.
--|
--|   Examples:
--|   * `Function.curry (fun (x, y) => x + y) 3 5 = 8`
--|   * `Function.curry Prod.swap 3 "five" = ("five", 3)`
-- total

--| def Function.uncurry.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {φ : Sort u_3} :
--|    (α → β → φ) → α × β → φ
--|   Transforms a two-parameter function into an equivalent function from pairs.
--|
--|   Examples:
--|   * `Function.uncurry List.drop (1, ["a", "b", "c"]) = ["b", "c"]`
--|   * `[("orange", 2), ("android", 3) ].map (Function.uncurry String.take) = ["or", "and"]`
-- total

--| def Function.Injective.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} (f : α → β) : Prop
--|   A function `f : α → β` is called injective if `f x = f y` implies `x = y`.
-- total

--| def Function.Surjective.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} (f : α → β) : Prop
--|   A function `f : α → β` is called surjective if every `b : β` is equal to `f a` for some `a :
--|   α`.
-- total

--| def Function.LeftInverse.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} (g : β → α)
--|    (f : α → β) : Prop
--|   `LeftInverse g f` means that `g` is a left inverse to `f`. That is, `g ∘ f = id`.
-- total

--| def Function.HasLeftInverse.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} (f : α → β) : Prop
--|   `HasLeftInverse f` means that `f` has an unspecified left inverse.
-- total

--| def Function.RightInverse.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} (g : β → α)
--|    (f : α → β) : Prop
--|   `RightInverse g f` means that `g` is a right inverse to `f`. That is, `f ∘ g = id`.
-- total

--| def Function.HasRightInverse.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} (f : α → β) : Prop
--|   `HasRightInverse f` means that `f` has an unspecified right inverse.
-- total

/-! ## Tags of operations not declared in this module -/
