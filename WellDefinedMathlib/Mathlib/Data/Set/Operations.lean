module

public import Mathlib.Data.Set.Operations
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Logic.Function.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Set.Operations`

The tags that can first be stated in `Mathlib.Data.Set.Operations` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Set.InjOn.{u, v} {α : Type u} {β : Type v} (f : α → β) (s : Set α) : Prop
--|   `f` is injective on `s` if the restriction of `f` to `s` is injective.
-- `f` is only applied to the elements of `s`.
declare_well_defined {α β : Type*} (f : α → β) (s : Set α) :
  Set.InjOn f s if ∀ x ∈ s, DefinedAt (f x)

/-! ## Tags of operations not declared in this module -/
