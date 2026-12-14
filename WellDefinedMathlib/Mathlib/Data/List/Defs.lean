module

public import Mathlib.Data.List.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Set.Defs

/-!
# Well-definedness tags for `Mathlib.Data.List.Defs`

The tags that can first be stated in `Mathlib.Data.List.Defs` (see `scripts/mirror.py`). The imports
and the `--|` lines (the signature and the docstring of the declaration tagged below them) are
generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def List.getI.{u_1} {α : Type u_1} [Inhabited α] (l : List α) (n : ℕ) : α
--|   "Inhabited" `get` function: returns `default` instead of `none` in the case that the index is
--|   out of bounds.
-- Questionable: `default` out of bounds is documented, but it is not an entry
-- of the list (as `headI`).
declare_well_defined {α : Type*} [Inhabited α] (l : List α) (n : ℕ) : l.getI n if n < l.length

--| def List.headI.{u_1} {α : Type u_1} [Inhabited α] : List α → α
--|   The head of a list, or the default element of the type is the list is `nil`.
-- The docstring says that `[].headI = default`, but this is a junk value.
declare_well_defined {α : Type*} [Inhabited α] (l : List α) : l.headI if l ≠ []

--| def List.getLastI.{u_1} {α : Type u_1} [Inhabited α] : List α → α
--|   The last element of a list, with the default if list empty
-- Questionable: `default` for `[]` is documented, but `[]` has no last element
-- (as `headI`).
declare_well_defined {α : Type*} [Inhabited α] (l : List α) : l.getLastI if l ≠ []

--| def List.takeI.{u_1} {α : Type u_1} [Inhabited α] (n : ℕ) (l : List α) : List α
--|   "Inhabited" `take` function: Take `n` elements from a list `l`. If `l` has less than `n`
--|   elements, append `n - length l` elements `default`.
-- Questionable: padding with `default` is documented, but the padding is not
-- taken from the list (as `getI`).
declare_well_defined {α : Type*} [Inhabited α] (n : ℕ) (l : List α) :
    List.takeI n l if n ≤ l.length

/-! ## Tags of operations not declared in this module -/
