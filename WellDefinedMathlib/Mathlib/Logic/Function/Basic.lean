module

public import Mathlib.Logic.Function.Basic
import all Mathlib.Logic.Function.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Set.Defs
public import WellDefinedMathlib.Mathlib.Logic.Function.Defs

/-!
# Well-definedness tags for `Mathlib.Logic.Function.Basic`

Mirror of `Mathlib.Logic.Function.Basic` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Logic.Function.Basic`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Function.eval.{u_1, u_4} {α : Sort u_1} {β : α → Sort u_4} (x : α)
--|    (f : (x : α) → β x) : β x
--|   Evaluate a function at an argument. Useful if you want to talk about the partially applied
--|   `Function.eval x : (∀ x, β x) → β x`.
-- total

--| def Function.Injective.decidableEq.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} {f : α → β}
--|    [DecidableEq β] (I : Function.Injective f) : DecidableEq α
--|   If the co-domain `β` of an injective function `f : α → β` has decidable equality, then the
--|   domain `α` also has decidable equality.
-- total

--| def Function.IsPartialInv.{u_4, u_5} {α : Type u_4} {β : Sort u_5} (f : α → β)
--|    (g : β → Option α) : Prop
--|   `g` is a partial inverse to `f` (an injective but not necessarily surjective function) if `g y
--|   = some x` implies `f x = y`, and `g y = none` implies that `y` is not in the range of `f`.
-- total

--| def Function.partialInv.{u_4, u_5} {α : Type u_4} {β : Sort u_5} (f : α → β) (b : β) :
--|    Option α
--|   We can use choice to construct explicitly a partial inverse for a given injective function
--|   `f`.
-- `none` off the range, a chosen preimage on it: an honest partial inverse.
-- total

--| def Function.invFun.{u, u_3} {α : Sort u} {β : Sort u_3} [Nonempty α] (f : α → β) : β → α
--|   The inverse of a function (which is a left inverse if `f` is injective and a right inverse if
--|   `f` is surjective).
-- `Classical.arbitrary α` off the range of `f` (`invFun_neg`).
declare_well_defined {α β : Sort*} [Nonempty α] (f : α → β) (b : β) :
  Function.invFun f b if ∃ a, f a = b

--| def Function.surjInv.{u, v} {α : Sort u} {β : Sort v} {f : α → β}
--|    (h : Function.Surjective f) (b : β) : α
--|   The inverse of a surjective function. (Unlike `invFun`, this does not require `α` to be
--|   inhabited.)
-- total

--| def Function.update.{u, v} {α : Sort u} {β : α → Sort v} [DecidableEq α]
--|    (f : (a : α) → β a) (a' : α) (v : β a') (a : α) : β a
--|   Replacing the value of a function at a given point by a given value.
-- total

--| def Function.extend.{u_1, u_2, u_3} {α : Sort u_1} {β : Sort u_2} {γ : Sort u_3}
--|    (f : α → β) (g : α → γ) (j : β → γ) : β → γ
--|   Extension of a function `g : α → γ` along a function `f : α → β`.
--|
--|   For every `a : α`, `f a` is sent to `g a`. `f` might not be surjective, so we use an auxiliary
--|   function `j : β → γ` by sending `b : β` not in the range of `f` to `j b`. If you do not care
--|   about the behavior outside the range, `j` can be used as a junk value by setting it to be `0`
--|   or `Classical.arbitrary` (assuming `γ` is nonempty).
--|
--|   …
declare_well_defined {α β γ : Sort*} (f : α → β) (g : α → γ) (j : β → γ) :
    Function.extend f g j if Function.FactorsThrough g f

--| def Function.FactorsThrough.{u_1, u_2, u_3} {α : Sort u_1} {β : Sort u_2} {γ : Sort u_3}
--|    (g : α → γ) (f : α → β) : Prop
--|   g factors through f : `f a = f b → g a = g b`
-- total

--| instance Function.hasUncurryBase.{u_1, u_2} {α : Type u_1} {β : Type u_2} :
--|    Function.HasUncurry (α → β) α β

--| instance Function.hasUncurryInduction.{u_1, u_2, u_3, u_4} {α : Type u_1} {β : Type u_2}
--|    {γ : Type u_3} {δ : Type u_4} [Function.HasUncurry β γ δ] :
--|    Function.HasUncurry (α → β) (α × γ) δ

--| def Function.Involutive.{u_1} {α : Sort u_1} (f : α → α) : Prop
--|   A function is involutive, if `f ∘ f = id`.
-- total

--| def Function.Injective2.{u_1, u_2, u_3} {α : Sort u_1} {β : Sort u_2} {γ : Sort u_3}
--|    (f : α → β → γ) : Prop
--|   The property of a binary function `f : α → β → γ` being injective. Mathematically this should
--|   be thought of as the corresponding function `α × β → γ` being injective.
-- total

--| def Function.sometimes.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} [Nonempty β] (f : α → β) :
--|    β
--|   `sometimes f` evaluates to some value of `f`, if it exists. This function is especially
--|   interesting in the case where `α` is a proposition, in which case `f` is necessarily a
--|   constant function, so that `sometimes f = f a` for all `a`.
-- An arbitrary element of `β` if `α` is empty: there is no value of `f`.
declare_well_defined {α β : Sort*} [Nonempty β] (f : α → β) :
  Function.sometimes f if Nonempty α

--| def Set.piecewise.{u, v} {α : Type u} {β : α → Sort v} (s : Set α) (f g : (i : α) → β i)
--|    [(j : α) → Decidable (j ∈ s)] (i : α) : β i
--|   `s.piecewise f g` is the function equal to `f` on the set `s`, and to `g` on its complement.
-- total

--| def Set.SeparatesPoints.{u_3, u_4} {α : Type u_3} {β : Type u_4} (A : Set (α → β)) : Prop
--|   A set of functions "separates points" if for each pair of distinct points there is a function
--|   taking different values on them.
-- total

/-! ## Tags of operations not declared in this module -/
