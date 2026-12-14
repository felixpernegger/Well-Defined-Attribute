module

public import Mathlib.Logic.Function.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Set.Defs

/-!
# Well-definedness tags for `Mathlib.Logic.Function.Basic`

The tags that can first be stated in `Mathlib.Logic.Function.Basic` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Function.invFun.{u, u_3} {α : Sort u} {β : Sort u_3} [Nonempty α] (f : α → β) : β → α
--|   The inverse of a function (which is a left inverse if `f` is injective and a right inverse if
--|   `f` is surjective).
-- `Classical.arbitrary α` off the range of `f` (`invFun_neg`).
declare_well_defined {α β : Sort*} [Nonempty α] (f : α → β) (b : β) :
  Function.invFun f b if ∃ a, f a = b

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

--| def Function.sometimes.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} [Nonempty β] (f : α → β) :
--|    β
--|   `sometimes f` evaluates to some value of `f`, if it exists. This function is especially
--|   interesting in the case where `α` is a proposition, in which case `f` is necessarily a
--|   constant function, so that `sometimes f = f a` for all `a`.
-- An arbitrary element of `β` if `α` is empty: there is no value of `f`.
declare_well_defined {α β : Sort*} [Nonempty β] (f : α → β) :
  Function.sometimes f if Nonempty α

/-! ## Tags of operations not declared in this module -/
