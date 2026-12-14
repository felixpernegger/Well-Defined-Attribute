module

public import Mathlib.Data.Set.Defs
public import WellDefinedMathlib.Core

/-!
# Well-definedness tags for `Mathlib.Data.Set.Defs`

The tags that can first be stated in `Mathlib.Data.Set.Defs` (see `scripts/mirror.py`). The imports
and the `--|` lines (the signature and the docstring of the declaration tagged below them) are
generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Set.image.{u, v} {α : Type u} {β : Type v} (f : α → β) (s : Set α) : Set β
--|   The image of `s : Set α` by `f : α → β`, written `f '' s`, is the set of `b : β` such that `f
--|   a = b` for some `a ∈ s`.
-- `f` is only applied to the elements of `s`.
declare_well_defined {α β : Type*} (f : α → β) (s : Set α) :
  Set.image f s if ∀ x ∈ s, DefinedAt (f x)

/-! ## Tags of operations not declared in this module -/
