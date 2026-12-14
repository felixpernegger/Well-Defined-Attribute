module

public import Init.Data.List.BasicAux
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.Basic

/-!
# Well-definedness tags for `Init.Data.List.BasicAux`

The tags that can first be stated in `Init.Data.List.BasicAux` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def List.getLast!.{u_1} {α : Type u_1} [Inhabited α] : List α → α
--|   Returns the last element in the list. Panics and returns `default` if the list is empty.
--|
--|   Safer alternatives include:
--|   * `getLast?`, which returns an `Option`,
--|   * `getLastD`, which takes a fallback value for empty lists, and
--|   * `getLast`, which requires a proof that the list is non-empty.
--|
--|   …
-- Panics on `[]` (value `default`, resp. `[]`).
declare_well_defined {α : Type _} [Inhabited α] (l : List α) : l.getLast! if
    l ≠ []

--| def List.head!.{u_1} {α : Type u_1} [Inhabited α] : List α → α
--|   Returns the first element in the list. If the list is empty, panics and returns `default`.
--|
--|   Safer alternatives include:
--|   * `List.head`, which requires a proof that the list is non-empty,
--|   * `List.head?`, which returns an `Option`, and
--|   * `List.headD`, which returns an explicitly-provided fallback value on empty lists.
-- Panics on `[]` (value `default`, resp. `[]`).
declare_well_defined {α : Type _} [Inhabited α] (l : List α) : l.head! if l ≠ []

--| def List.tail!.{u_1} {α : Type u_1} : List α → List α
--|   Drops the first element of a nonempty list, returning the tail. If the list is empty, this
--|   function panics when executed and returns the empty list.
--|
--|   Safer alternatives include
--|   * `tail`, which returns the empty list without panicking,
--|   * `tail?`, which returns an `Option`, and
--|   * `tailD`, which returns a fallback value when passed the empty list.
--|   …
-- Panics on `[]` (value `default`, resp. `[]`).
declare_well_defined {α : Type _} (l : List α) : l.tail! if l ≠ []

/-! ## Tags of operations not declared in this module -/
