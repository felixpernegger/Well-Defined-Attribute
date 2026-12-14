module

public import Init.Data.Array.Basic
import all Init.Data.Array.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.Set
public import WellDefinedMathlib.Init.GetElem

/-!
# Well-definedness tags for `Init.Data.Array.Basic`

The tags that can first be stated in `Init.Data.Array.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (the signature and the docstring of the declaration tagged below them) are
generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Array.pop.{u} {α : Type u} (xs : Array α) : Array α
--|   Removes the last element of an array. If the array is empty, then it is returned unmodified.
--|   The modification is performed in-place when the reference to the array is unique.
--|
--|   Examples:
--|   * `#[1, 2, 3].pop = #[1, 2]`
--|   * `#["orange", "yellow"].pop = #["orange"]`
--|   * `(#[] : Array String).pop = #[]`
-- Questionable: on `#[]` this documentedly returns `#[]`.
declare_well_defined {α : Type _} (xs : Array α) : xs.pop if xs.size ≠ 0 by
  · intro h'
    apply h_wd
    simp [Array.size, h']

--| def Array.swapIfInBounds.{u} {α : Type u} (xs : Array α) (i j : Nat) : Array α
--|   Swaps two elements of an array, returning the array unchanged if either index is out of
--|   bounds. The modification is performed in-place when the reference to the array is unique.
--|
--|   Examples:
--|   * `#["red", "green", "blue", "brown"].swapIfInBounds 0 3 = #["brown", "green", "blue", "red"]`
--|   * `#["red", "green", "blue", "brown"].swapIfInBounds 0 2 = #["blue", "green", "red", "brown"]`
--|   * `#["red", "green", "blue", "brown"].swapIfInBounds 1 2 = #["red", "blue", "green", "brown"]`
--|   …
-- Questionable: an out-of-bounds index documentedly leaves the array unchanged.
declare_well_defined {α : Type _} (xs : Array α) (i j : Nat) :
    xs.swapIfInBounds i j if [i < xs.size, j < xs.size]

--| def Array.back!.{u} {α : Type u} [Inhabited α] (xs : Array α) : α
--|   Returns the last element of an array, or panics if the array is empty.
--|
--|   Safer alternatives include `Array.back`, which requires a proof the array is non-empty, and
--|   `Array.back?`, which returns an `Option`.
-- Panics (value `default`) on `#[]`.
declare_well_defined {α : Type _} [Inhabited α] (xs : Array α) : xs.back! if
    xs.size ≠ 0

--| def Array.swapAt!.{u} {α : Type u} (xs : Array α) (i : Nat) (v : α) : α × Array α
--|   Swaps a new element with the element at the given index. Panics if the index is out of bounds.
--|
--|   Returns the value formerly found at `i`, paired with an array in which the value at `i` has
--|   been replaced with `v`.
--|
--|   Examples:
--|   * `#["spinach", "broccoli", "carrot"].swapAt! 1 "pepper" = (#["spinach", "pepper", "carrot"],
--|   …
-- Panics (value `default`, resp. the input) out of bounds.
declare_well_defined {α : Type _} (xs : Array α) (i : Nat) (v : α) :
    xs.swapAt! i v if i < xs.size

--| def Array.modify.{u} {α : Type u} (xs : Array α) (i : Nat) (f : α → α) : Array α
--|   Replaces the element at the given index, if it exists, with the result of applying `f` to it.
--|   If the index is invalid, the array is returned unmodified.
--|
--|   Examples:
--|   * `#[1, 2, 3].modify 0 (· * 10) = #[10, 2, 3]`
--|   * `#[1, 2, 3].modify 2 (· * 10) = #[1, 2, 30]`
--|   * `#[1, 2, 3].modify 3 (· * 10) = #[1, 2, 3]`
-- Questionable: an out-of-bounds index documentedly leaves the array unchanged.
declare_well_defined {α : Type _} (xs : Array α) (i : Nat) (f : α → α) :
    xs.modify i f if i < xs.size

--| def Array.modifyOp.{u} {α : Type u} (xs : Array α) (idx : Nat) (f : α → α) : Array α
--|   Replaces the element at the given index, if it exists, with the result of applying `f` to it.
--|   If the index is invalid, the array is returned unmodified.
--|
--|   Examples:
--|   * `#[1, 2, 3].modifyOp 0 (· * 10) = #[10, 2, 3]`
--|   * `#[1, 2, 3].modifyOp 2 (· * 10) = #[1, 2, 30]`
--|   * `#[1, 2, 3].modifyOp 3 (· * 10) = #[1, 2, 3]`
-- Questionable: an out-of-bounds index documentedly leaves the array unchanged.
declare_well_defined {α : Type _} (xs : Array α) (i : Nat) (f : α → α) :
    xs.modifyOp i f if i < xs.size

--| def Array.findSome!.{u, v} {α : Type u} {β : Type v} [Inhabited β] (f : α → Option β)
--|    (xs : Array α) : β
--|   Returns the first non-`none` result of applying the function `f` to each element of the array,
--|   in order. Panics if `f` returns `none` for all elements.
--|
--|   Example:
--|   ```lean example
--|   #eval #[7, 6, 5, 8, 1, 2, 6].findSome? fun i =>
--|     if i < 5 then
--|   …
-- Panics (value `default`) if `f` returns `none` everywhere.
declare_well_defined {α β : Type _} [Inhabited β] (f : α → Option β) (xs : Array α) :
    xs.findSome! f if xs.findSome? f ≠ none

--| def Array.findIdx.{u} {α : Type u} (p : α → Bool) (as : Array α) : Nat
--|   Returns the index of the first element for which `p` returns `true`, or the size of the array
--|   if there is no such element.
--|
--|   Examples:
--|   * `#[7, 6, 5, 8, 1, 2, 6].findIdx (· < 5) = 4`
--|   * `#[7, 6, 5, 8, 1, 2, 6].findIdx (· < 1) = 7`
-- `as.size` if no element satisfies `p`.
declare_well_defined {α : Type _} (p : α → Bool) (as : Array α) : as.findIdx p if
    as.any p

--| def Array.idxOf.{u} {α : Type u} [BEq α] (a : α) : Array α → Nat
--|   Returns the index of the first element equal to `a`, or the size of the array if no element is
--|   equal to `a`.
--|
--|   Examples:
--|   * `#["carrot", "potato", "broccoli"].idxOf "carrot" = 0`
--|   * `#["carrot", "potato", "broccoli"].idxOf "broccoli" = 2`
--|   * `#["carrot", "potato", "broccoli"].idxOf "tomato" = 3`
--|   * `#["carrot", "potato", "broccoli"].idxOf "anything else" = 3`
-- `as.size` if `a` does not occur.
-- The body tests `x == a`, `contains` tests `a == x`: they agree only for a symmetric `BEq`.
declare_well_defined {α : Type _} [BEq α] (a : α) (as : Array α) : as.idxOf a if
    as.any (· == a)

--| def Array.eraseIdxIfInBounds.{u} {α : Type u} (xs : Array α) (i : Nat) : Array α
--|   Removes the element at a given index from an array. Does nothing if the index is out of
--|   bounds.
--|
--|   This function takes worst-case `O(n)` time because it back-shifts all elements at positions
--|   greater than `i`.
--|
--|   Examples:
--|   …
-- Questionable: an out-of-bounds index documentedly leaves the array unchanged.
declare_well_defined {α : Type _} (xs : Array α) (i : Nat) :
    xs.eraseIdxIfInBounds i if i < xs.size

--| def Array.eraseIdx!.{u} {α : Type u} (xs : Array α) (i : Nat) : Array α
--|   Removes the element at a given index from an array. Panics if the index is out of bounds.
--|
--|   This function takes worst-case `O(n)` time because it back-shifts all elements at positions
--|   greater than `i`.
-- Panics (value `default`, resp. the input) out of bounds.
declare_well_defined {α : Type _} (xs : Array α) (i : Nat) : xs.eraseIdx! i if
    i < xs.size

--| def Array.insertIdx!.{u} {α : Type u} (as : Array α) (i : Nat) (a : α) : Array α
--|   Inserts an element into an array at the specified index. Panics if the index is greater than
--|   the size of the array.
--|
--|   In other words, the new element is inserted into the array `as` after the first `i` elements
--|   of `as`.
--|
--|   This function takes worst case `O(n)` time because it has to swap the inserted element into
--|   …
-- Panics (value `default`, resp. the input) out of bounds.
declare_well_defined {α : Type _} (as : Array α) (i : Nat) (a : α) :
    as.insertIdx! i a if i ≤ as.size

--| def Array.insertIdxIfInBounds.{u} {α : Type u} (as : Array α) (i : Nat) (a : α) : Array α
--|   Inserts an element into an array at the specified index. The array is returned unmodified if
--|   the index is greater than the size of the array.
--|
--|   In other words, the new element is inserted into the array `as` after the first `i` elements
--|   of `as`.
--|
--|   This function takes worst case `O(n)` time because it has to swap the inserted element into
--|   …
-- Questionable: an out-of-bounds index documentedly leaves the array unchanged.
declare_well_defined {α : Type _} (as : Array α) (i : Nat) (a : α) :
    as.insertIdxIfInBounds i a if i ≤ as.size

/-! ## Tags of operations not declared in this module -/
