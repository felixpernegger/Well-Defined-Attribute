module

public import Init.Data.List.BasicAux
import all Init.Data.List.BasicAux
public import WellDefined
public import WellDefinedMathlib.Init.Data.Bool
public import WellDefinedMathlib.Init.Data.Prod

/-!
# Well-definedness tags for `Init.Data.List.BasicAux`

Mirror of `Init.Data.List.BasicAux` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.List.BasicAux`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def List.getD.{u_1} {α : Type u_1} (as : List α) (i : Nat) (fallback : α) : α
--|   Returns the element at the provided index, counting from `0`. Returns `fallback` if the index
--|   is out of bounds.
--|
--|   To return an `Option` depending on whether the index is in bounds, use `as[i]?`. To panic if
--|   the index is out of bounds, use `as[i]!`.
--|
--|   Examples:
--|   …
-- total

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

--| def List.partitionM.{u_1} {m : Type → Type u_1} {α : Type} [Monad m] (p : α → m Bool)
--|    (l : List α) : m (List α × List α)
--|   Returns a pair of lists that together contain all the elements of `as`. The first list
--|   contains those elements for which the monadic predicate `p` returns `true`, and the second
--|   contains those for which `p` returns `false`. The list's elements are examined in order, from
--|   left to right.
--|
--|   This is a monadic version of `List.partition`.
--|
--|   …
-- skip: monadic

--| def List.partitionMap.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3}
--|    (f : α → β ⊕ γ) (l : List α) : List β × List γ
--|   Applies a function that returns a disjoint union to each element of a list, collecting the
--|   `Sum.inl` and `Sum.inr` results into separate lists.
--|
--|   Examples:
--|   * `[0, 1, 2, 3].partitionMap (fun x => if x % 2 = 0 then .inl x else .inr x) = ([0, 2], [1,
--|   3])`
--|   * `[0, 1, 2, 3].partitionMap (fun x => if x = 0 then .inl x else .inr x) = ([0], [1, 2, 3])`
-- total

--| def List.mapMonoM.{u_1, u_2} {m : Type u_1 → Type u_2} {α : Type u_1} [Monad m]
--|    (as : List α) (f : α → m α) : m (List α)
--|   Applies a monadic function to each element of a list, returning the list of results. The
--|   function is monomorphic: it is required to return a value of the same type. The internal
--|   implementation uses pointer equality, and does not allocate a new list if the result of each
--|   function call is pointer-equal to its argument.
-- skip: monadic

--| def List.mapMono.{u_1} {α : Type u_1} (as : List α) (f : α → α) : List α
--|   Applies a function to each element of a list, returning the list of results. The function is
--|   monomorphic: it is required to return a value of the same type. The internal implementation
--|   uses pointer equality, and does not allocate a new list if the result of each function call is
--|   pointer-equal to its argument.
--|
--|   For verification purposes, `List.mapMono = List.map`.
-- total

/-! ## Tags of operations not declared in this module -/
