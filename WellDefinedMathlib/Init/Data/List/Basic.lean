module

public import Init.Data.List.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Prelude

/-!
# Well-definedness tags for `Init.Data.List.Basic`

The tags that can first be stated in `Init.Data.List.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (the signature and the docstring of the declaration tagged below them) are
generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def List.tail.{u} {α : Type u} : List α → List α
--|   Drops the first element of a nonempty list, returning the tail. Returns `[]` when the argument
--|   is empty.
--|
--|   Examples:
--|   * `["apple", "banana", "grape"].tail = ["banana", "grape"]`
--|   * `["apple"].tail = []`
--|   * `([] : List String).tail = []`
-- Questionable: on `[]` this documentedly returns `[]`.
declare_well_defined {α : Type _} (l : List α) : l.tail if l ≠ []

--| abbrev List.extract.{u} {α : Type u} (l : List α) (start : Nat := 0)
--|    (stop : Nat := l.length) : List α
--|   Returns the slice of `l` from indices `start` (inclusive) to `stop` (exclusive).
--|
--|   Examples:
--|   * [0, 1, 2, 3, 4, 5].extract 1 2 = [1]
--|   * [0, 1, 2, 3, 4, 5].extract 2 2 = []
--|   * [0, 1, 2, 3, 4, 5].extract 2 4 = [2, 3]
--|   * [0, 1, 2, 3, 4, 5].extract 2 = [2, 3, 4, 5]
--|   * [0, 1, 2, 3, 4, 5].extract (stop := 2) = [0, 1]
-- Questionable: like `Array.extract`, `stop` is clamped and `start ≥ stop` gives `[]`.
declare_well_defined {α : Type _} (l : List α) (start stop : Nat) :
    l.extract start stop if [start ≤ stop, stop ≤ l.length]

--| def List.dropLast.{u_1} {α : Type u_1} : List α → List α
--|   Removes the last element of the list, if one exists.
--|
--|   Examples:
--|   * `[].dropLast = []`
--|   * `["tea"].dropLast = []`
--|   * `["tea", "coffee", "juice"].dropLast = ["tea", "coffee"]`
-- Questionable: on `[]` this documentedly returns `[]`.
declare_well_defined {α : Type _} (l : List α) : l.dropLast if l ≠ []

--| def List.modifyTailIdx.{u} {α : Type u} (l : List α) (i : Nat) (f : List α → List α) :
--|    List α
--|   Replaces the `n`th tail of `l` with the result of applying `f` to it. Returns the input
--|   without using `f` if the index is larger than the length of the List.
--|
--|   Examples:
--|   ```lean example
--|   ["circle", "square", "triangle"].modifyTailIdx 1 List.reverse
--|   ```
--|   …
-- Questionable: an out-of-bounds index documentedly leaves the list unchanged.
declare_well_defined {α : Type _} (l : List α) (i : Nat) (f : List α → List α) :
    l.modifyTailIdx i f if i ≤ l.length

--| def List.modifyHead.{u} {α : Type u} (f : α → α) : List α → List α
--|   Replace the head of the list with the result of applying `f` to it. Returns the empty list if
--|   the list is empty.
--|
--|   Examples:
--|   * `[1, 2, 3].modifyHead (· * 10) = [10, 2, 3]`
--|   * `[].modifyHead (· * 10) = []`
-- Questionable: on `[]` this documentedly returns `[]`.
declare_well_defined {α : Type _} (f : α → α) (l : List α) : l.modifyHead f if l ≠ []

--| def List.modify.{u} {α : Type u} (l : List α) (i : Nat) (f : α → α) : List α
--|   Replaces the element at the given index, if it exists, with the result of applying `f` to it.
--|   If the index is invalid, the list is returned unmodified.
--|
--|   Examples:
--|   * `[1, 2, 3].modify 0 (· * 10) = [10, 2, 3]`
--|   * `[1, 2, 3].modify 2 (· * 10) = [1, 2, 30]`
--|   * `[1, 2, 3].modify 3 (· * 10) = [1, 2, 3]`
-- Questionable: an out-of-bounds index documentedly leaves the list unchanged.
-- trusted: false obligation, the body passes `modifyHead f` (tagged `l ≠ []`) to `modifyTailIdx`,
-- which applies it only to the nonempty tail at `i`; it is checked on every list
declare_well_defined trusted {α : Type _} (l : List α) (i : Nat) (f : α → α) :
    l.modify i f if i < l.length

--| def List.insertIdx.{u} {α : Type u} (xs : List α) (i : Nat) (a : α) : List α
--|   Inserts an element into a list at the specified index. If the index is greater than the length
--|   of the list, then the list is returned unmodified.
--|
--|   In other words, the new element is inserted into the list `l` after the first `i` elements of
--|   `l`.
--|
--|   Examples:
--|   …
-- Questionable: an out-of-bounds index documentedly leaves the list unchanged.
declare_well_defined {α : Type _} (xs : List α) (i : Nat) (a : α) :
    xs.insertIdx i a if i ≤ xs.length

--| def List.eraseIdx.{u} {α : Type u} (l : List α) (i : Nat) : List α
--|   Removes the element at the specified index. If the index is out of bounds, the list is
--|   returned unmodified.
--|
--|   `O(i)`.
--|
--|   Examples:
--|   * `[0, 1, 2, 3, 4].eraseIdx 0 = [1, 2, 3, 4]`
--|   …
-- Questionable: an out-of-bounds index documentedly leaves the list unchanged.
declare_well_defined {α : Type _} (l : List α) (i : Nat) :
    l.eraseIdx i if i < l.length

--| def List.findIdx.{u} {α : Type u} (p : α → Bool) (l : List α) : Nat
--|   Returns the index of the first element for which `p` returns `true`, or the length of the list
--|   if there is no such element.
--|
--|   Examples:
--|   * `[7, 6, 5, 8, 1, 2, 6].findIdx (· < 5) = 4`
--|   * `[7, 6, 5, 8, 1, 2, 6].findIdx (· < 1) = 7`
-- `l.length` if no element satisfies `p`.
declare_well_defined {α : Type _} (p : α → Bool) (l : List α) : l.findIdx p if
    l.any p

--| def List.idxOf.{u} {α : Type u} [BEq α] (a : α) : List α → Nat
--|   Returns the index of the first element equal to `a`, or the length of the list if no element
--|   is equal to `a`.
--|
--|   Examples:
--|   * `["carrot", "potato", "broccoli"].idxOf "carrot" = 0`
--|   * `["carrot", "potato", "broccoli"].idxOf "broccoli" = 2`
--|   * `["carrot", "potato", "broccoli"].idxOf "tomato" = 3`
--|   * `["carrot", "potato", "broccoli"].idxOf "anything else" = 3`
-- `l.length` if `a` does not occur.
-- The body tests `x == a`, `contains` tests `a == x`: they agree only for a symmetric `BEq`.
declare_well_defined {α : Type _} [BEq α] (a : α) (l : List α) : l.idxOf a if
    l.any (· == a)

--| def List.countP.go.{u} {α : Type u} (p : α → Bool) : List α → Nat → Nat
--|   Auxiliary for `countP`: `countP.go p l acc = countP p l + acc`.
-- `p` is only applied to the elements of `l`.
declare_well_defined {α : Type _} (p : α → Bool) (l : List α) (acc : Nat) :
  List.countP.go p l acc if ∀ x ∈ l, DefinedAt (p x)

--| def List.countP.{u} {α : Type u} (p : α → Bool) (l : List α) : Nat
--|   Counts the number of elements in the list `l` that satisfy the Boolean predicate `p`.
--|
--|   Examples:
--|   * `[1, 2, 3, 4, 5].countP (· % 2 == 0) = 2`
--|   * `[1, 2, 3, 4, 5].countP (· < 5) = 4`
--|   * `[1, 2, 3, 4, 5].countP (· > 5) = 0`
-- As `countP.go` (declared after `countP`, but its tag is needed by the check of this one).
declare_well_defined {α : Type _} (p : α → Bool) (l : List α) :
  l.countP p if ∀ x ∈ l, DefinedAt (p x)

/-! ## Tags of operations not declared in this module -/
