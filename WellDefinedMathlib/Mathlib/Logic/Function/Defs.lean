module

public import Mathlib.Logic.Function.Defs
import all Mathlib.Logic.Function.Defs
public import WellDefinedMathlib.Core

/-!
# Well-definedness tags for `Mathlib.Logic.Function.Defs`

Mirror of `Mathlib.Logic.Function.Defs` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Logic.Function.Defs`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Function.dcomp.{u₁, u₂, u₃} {α : Sort u₁} {β : α → Sort u₂}
--|    {φ : {x : α} → β x → Sort u₃} (f : {x : α} → (y : β x) → φ y) (g : (x : α) → β x)
--|    (x : α) : φ (g x)
--|   Composition of dependent functions: `(f ∘' g) x = f (g x)`, where type of `g x` depends on `x`
--|   and type of `f (g x)` depends on `x` and `g x`.
-- total

--| def Function.prod.{u_1, u_2, u_3} {ι : Sort u_3} {α : ι → Type u_1} {β : ι → Type u_2}
--|    (f : (i : ι) → α i) (g : (i : ι) → β i) (i : ι) : α i × β i
--|   Product of functions: `Function.prod f g i = (f i, g i)`, where the types of `f i` and `g i`
--|   may depend on `i`.
-- total

--| def Function.diag.{u_1} {α : Type u_1} : α → α × α
--|   The diagonal map into `Prod`.
-- total

--| abbrev Function.onFun.{u₁, u₂, u₃} {α : Sort u₁} {β : Sort u₂} {φ : Sort u₃} (f : β → β → φ)
--|    (g : α → β) : α → α → φ
--|   Given functions `f : β → β → φ` and `g : α → β`, produce a function `α → α → φ` that evaluates
--|   `g` on each argument, then applies `f` to the results. Can be used, e.g., to transfer a
--|   relation from `β` to `α`.
-- total

--| abbrev Function.swap.{u₁, u₂, u₃} {α : Sort u₁} {β : Sort u₂} {φ : α → β → Sort u₃}
--|    (f : (x : α) → (y : β) → φ x y) (y : β) (x : α) : φ x y
--|   For a two-argument function `f`, `swap f` is the same function but taking the arguments in the
--|   reverse order. `swap f y x = f x y`.
-- total

--| def Function.Bijective.{u₁, u₂} {α : Sort u₁} {β : Sort u₂} (f : α → β) : Prop
--|   A function is called bijective if it is both injective and surjective.
-- total

--| def Function.bicompl.{u_1, u_2, u_3, u_4, u_5} {α : Sort u_1} {β : Sort u_2}
--|    {γ : Sort u_3} {δ : Sort u_4} {ε : Sort u_5} (f : γ → δ → ε) (g : α → γ) (h : β → δ)
--|    (a : α) (b : β) : ε
--|   Compose a binary function `f` with a pair of unary functions `g` and `h`. If both arguments of
--|   `f` have the same type and `g = h`, then `bicompl f g g = f on g`.
-- total

--| def Function.bicompr.{u_1, u_2, u_3, u_4} {α : Sort u_1} {β : Sort u_2} {γ : Sort u_3}
--|    {δ : Sort u_4} (f : γ → δ) (g : α → β → γ) (a : α) (b : β) : δ
--|   Compose a unary function `f` with a binary function `g`.
-- total

--| def Function.IsFixedPt.{u₁} {α : Type u₁} (f : α → α) (x : α) : Prop
--|   A point `x` is a fixed point of `f : α → α` if `f x = x`.
-- total

--| def Pi.map.{u_1, u_2, u_3} {ι : Sort u_1} {α : ι → Sort u_2} {β : ι → Sort u_3}
--|    (f : (i : ι) → α i → β i) : ((i : ι) → α i) → (i : ι) → β i
--|   Sends a dependent function `a : ∀ i, α i` to a dependent function `Pi.map f a : ∀ i, β i` by
--|   applying `f i` to `i`-th component.
-- total

/-! ## Tags of operations not declared in this module -/
