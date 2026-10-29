module

public import Init.Data.List.Impl
import all Init.Data.List.Impl
public import WellDefined
public import WellDefinedMathlib.Init.Data.List.Lemmas

/-!
# Well-definedness tags for `Init.Data.List.Impl`

Mirror of `Init.Data.List.Impl` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.List.Impl`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def List.setTR.{u_1} {α : Type u_1} (l : List α) (n : Nat) (a : α) : List α
--|   Replaces the value at (zero-based) index `n` in `l` with `a`. If the index is out of bounds,
--|   then the list is returned unmodified.
--|
--|   This is a tail-recursive version of `List.set` that's used at runtime.
--|
--|   Examples:
--|   * `["water", "coffee", "soda", "juice"].set 1 "tea" = ["water", "tea", "soda", "juice"]`
--|   * `["water", "coffee", "soda", "juice"].set 4 "tea" = ["water", "coffee", "soda", "juice"]`
-- skip: runtime implementation

--| def List.filterMapTR.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α → Option β)
--|    (l : List α) : List β
--|   Applies a function that returns an `Option` to each element of a list, collecting the
--|   non-`none` values.
--|
--|   `O(|l|)`. This is a tail-recursive version of `List.filterMap`, used at runtime.
--|
--|   Example:
--|   ```lean example
--|   …
-- skip: runtime implementation

--| def List.filterMapTR.go.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α → Option β) :
--|    List α → Array β → List β
--|   Auxiliary for `filterMap`: `filterMap.go f l = acc.toList ++ filterMap f l`
-- skip: runtime implementation

--| def List.reduceOption.{u_1} {α : Type u_1} : List (Option α) → List α
--|   Drop `none`s from a list, and replace each remaining `some a` with `a`.
-- total

--| def List.foldrTR.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α → β → β) (init : β)
--|    (l : List α) : β
--|   Folds a function over a list from the right, accumulating a value starting with `init`. The
--|   accumulated value is combined with the each element of the list in reverse order, using `f`.
--|
--|   `O(|l|)`. This is the tail-recursive replacement for `List.foldr` in runtime code.
--|
--|   Examples:
--|   * `[a, b, c].foldrTR f init  = f a (f b (f c init))`
--|   …
-- skip: runtime implementation

--| def List.flatMapTR.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α → List β)
--|    (as : List α) : List β
--|   Applies a function that returns a list to each element of a list, and concatenates the
--|   resulting lists.
--|
--|   This is the tail-recursive version of `List.flatMap` that's used at runtime.
--|
--|   Examples:
--|   * `[2, 3, 2].flatMapTR List.range = [0, 1, 0, 1, 2, 0, 1]`
--|   * `["red", "blue"].flatMapTR String.toList = ['r', 'e', 'd', 'b', 'l', 'u', 'e']`
-- skip: runtime implementation

--| def List.flattenTR.{u_1} {α : Type u_1} (l : List (List α)) : List α
--|   Concatenates a list of lists into a single list, preserving the order of the elements.
--|
--|   `O(|flatten L|)`. This is a tail-recursive version of `List.flatten`, used in runtime code.
--|
--|   Examples:
--|   * `[["a"], ["b", "c"]].flattenTR = ["a", "b", "c"]`
--|   * `[["a"], [], ["b", "c"], ["d", "e", "f"]].flattenTR = ["a", "b", "c", "d", "e", "f"]`
-- skip: runtime implementation

--| def List.takeTR.{u_1} {α : Type u_1} (n : Nat) (l : List α) : List α
--|   Extracts the first `n` elements of `xs`, or the whole list if `n` is greater than `xs.length`.
--|
--|   `O(min n |xs|)`. This is a tail-recursive version of `List.take`, used at runtime.
--|
--|   Examples:
--|   * `[a, b, c, d, e].takeTR 0 = []`
--|   * `[a, b, c, d, e].takeTR 3 = [a, b, c]`
--|   * `[a, b, c, d, e].takeTR 6 = [a, b, c, d, e]`
-- skip: runtime implementation

--| def List.takeWhileTR.{u_1} {α : Type u_1} (p : α → Bool) (l : List α) : List α
--|   Returns the longest initial segment of `xs` for which `p` returns true.
--|
--|   `O(|xs|)`. This is a tail-recursive version of `List.take`, used at runtime.
--|
--|   Examples:
--|   * `[7, 6, 4, 8].takeWhileTR (· > 5) = [7, 6]`
--|   * `[7, 6, 6, 5].takeWhileTR (· > 5) = [7, 6, 6]`
--|   * `[7, 6, 6, 8].takeWhileTR (· > 5) = [7, 6, 6, 8]`
-- skip: runtime implementation

--| def List.dropLastTR.{u_1} {α : Type u_1} (l : List α) : List α
--|   Removes the last element of the list, if one exists.
--|
--|   This is a tail-recursive version of `List.dropLast`, used at runtime.
--|
--|   Examples:
--|   * `[].dropLastTR = []`
--|   * `["tea"].dropLastTR = []`
--|   * `["tea", "coffee", "juice"].dropLastTR = ["tea", "coffee"]`
-- skip: runtime implementation

--| def List.findRev?TR.{u_1} {α : Type u_1} (p : α → Bool) (l : List α) : Option α
--|   Tail recursive implementation of `findRev?`. This is only used at runtime.
-- skip: runtime implementation

--| def List.findSomeRev?TR.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α → Option β)
--|    (l : List α) : Option β
--|   Tail recursive implementation of `finSomedRev?`. This is only used at runtime.
-- skip: runtime implementation

--| def List.replaceTR.{u_1} {α : Type u_1} [BEq α] (l : List α) (b c : α) : List α
--|   Replaces the first element of the list `l` that is equal to `a` with `b`. If no element is
--|   equal to `a`, then the list is returned unchanged.
--|
--|   `O(|l|)`. This is a tail-recursive version of `List.replace` that's used in runtime code.
--|
--|   Examples:
--|   * `[1, 4, 2, 3, 3, 7].replaceTR 3 6 = [1, 4, 2, 6, 3, 7]`
--|   * `[1, 4, 2, 3, 3, 7].replaceTR 5 6 = [1, 4, 2, 3, 3, 7]`
-- skip: runtime implementation

--| def List.modifyTR.{u_1} {α : Type u_1} (l : List α) (i : Nat) (f : α → α) : List α
--|   Replaces the element at the given index, if it exists, with the result of applying `f` to it.
--|
--|   This is a tail-recursive version of `List.modify`.
--|
--|   Examples:
--|   * `[1, 2, 3].modifyTR 0 (· * 10) = [10, 2, 3]`
--|   * `[1, 2, 3].modifyTR 2 (· * 10) = [1, 2, 30]`
--|   * `[1, 2, 3].modifyTR 3 (· * 10) = [1, 2, 3]`
-- skip: runtime implementation

--| def List.insertIdxTR.{u_1} {α : Type u_1} (l : List α) (n : Nat) (a : α) : List α
--|   Inserts an element into a list at the specified index. If the index is greater than the length
--|   of the list, then the list is returned unmodified.
--|
--|   In other words, the new element is inserted into the list `l` after the first `i` elements of
--|   `l`.
--|
--|   This is a tail-recursive version of `List.insertIdx`, used at runtime.
--|   …
-- skip: runtime implementation

--| def List.eraseTR.{u_1} {α : Type u_1} [BEq α] (l : List α) (a : α) : List α
--|   Removes the first occurrence of `a` from `l`. If `a` does not occur in `l`, the list is
--|   returned unmodified.
--|
--|   `O(|l|)`.
--|
--|   This is a tail-recursive version of `List.erase`, used in runtime code.
--|
--|   …
-- skip: runtime implementation

--| def List.erasePTR.{u_1} {α : Type u_1} (p : α → Bool) (l : List α) : List α
--|   Removes the first element of a list for which `p` returns `true`. If no element satisfies `p`,
--|   then the list is returned unchanged.
--|
--|   This is a tail-recursive version of `eraseP`, used at runtime.
--|
--|   Examples:
--|   * `[2, 1, 2, 1, 3, 4].erasePTR (· < 2) = [2, 2, 1, 3, 4]`
--|   …
-- skip: runtime implementation

--| def List.eraseIdxTR.{u_1} {α : Type u_1} (l : List α) (n : Nat) : List α
--|   Removes the element at the specified index. If the index is out of bounds, the list is
--|   returned unmodified.
--|
--|   `O(i)`.
--|
--|   This is a tail-recursive version of `List.eraseIdx`, used at runtime.
--|
--|   …
-- skip: runtime implementation

--| def List.zipWithTR.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3}
--|    (f : α → β → γ) (as : List α) (bs : List β) : List γ
--|   Applies a function to the corresponding elements of two lists, stopping at the end of the
--|   shorter list.
--|
--|   `O(min |xs| |ys|)`. This is a tail-recursive version of `List.zipWith` that's used at runtime.
--|
--|   Examples:
--|   * `[1, 2].zipWithTR (· + ·) [5, 6] = [6, 8]`
--|   …
-- skip: runtime implementation

--| def List.zipIdxTR.{u_1} {α : Type u_1} (l : List α) (n : Nat := 0) : List (α × Nat)
--|   Pairs each element of a list with its index, optionally starting from an index other than `0`.
--|
--|   `O(|l|)`. This is a tail-recursive version of `List.zipIdx` that's used at runtime.
--|
--|   Examples:
--|   * `[a, b, c].zipIdxTR = [(a, 0), (b, 1), (c, 2)]`
--|   * `[a, b, c].zipIdxTR 5 = [(a, 5), (b, 6), (c, 7)]`
-- skip: runtime implementation

--| def List.intercalateTR.{u_1} {α : Type u_1} (sep : List α) (xs : List (List α)) : List α
--|   Alternates the lists in `xs` with the separator `sep`.
--|
--|   This is a tail-recursive version of `List.intercalate` used at runtime.
--|
--|   Examples:
--|   * `List.intercalateTR sep [] = []`
--|   * `List.intercalateTR sep [a] = a`
--|   …
-- skip: runtime implementation

/-! ## Tags of operations not declared in this module -/
