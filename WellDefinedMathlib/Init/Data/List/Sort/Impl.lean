module

public import Init.Data.List.Sort.Impl
import all Init.Data.List.Sort.Impl
public import WellDefined
public import WellDefinedMathlib.Init.Data.List.Sort.Basic

/-!
# Well-definedness tags for `Init.Data.List.Sort.Impl`

Mirror of `Init.Data.List.Sort.Impl` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.List.Sort.Impl`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def List.MergeSort.Internal.mergeTR.{u_1} {α : Type u_1} (l₁ l₂ : List α)
--|    (le : α → α → Bool) : List α
--|   `O(|l₁| + |l₂|)`. Merge two lists using `le` as a switch.
-- skip: runtime implementation of `List.mergeSort`

--| def List.MergeSort.Internal.splitRevAt.{u_1} {α : Type u_1} (n : Nat) (l : List α) :
--|    List α × List α
--|   Variant of `splitAt`, that does not reverse the first list, i.e `splitRevAt n l = ((l.take
--|   n).reverse, l.drop n)`.
--|
--|   This exists solely as an optimization for `mergeSortTR` and `mergeSortTR₂`, and should not be
--|   used elsewhere.
-- skip: runtime implementation of `List.mergeSort`

--| def List.MergeSort.Internal.mergeSortTR.{u_1} {α : Type u_1} (l : List α)
--|    (le : α → α → Bool := by exact fun a b => a ≤ b) : List α
--|   An intermediate speed-up for `mergeSort`. This version uses the tail-recursive `mergeTR`
--|   function as a subroutine.
--|
--|   This is not the final version we use at runtime, as `mergeSortTR₂` is faster. This definition
--|   is useful as an intermediate step in proving the `@[csimp]` lemma for `mergeSortTR₂`.
-- skip: runtime implementation of `List.mergeSort`

--| def List.MergeSort.Internal.splitRevInTwo.{u_1} {α : Type u_1} {n : Nat}
--|    (l : { l // l.length = n }) :
--|    { l // l.length = (n + 1) / 2 } × { l // l.length = n / 2 }
--|   Split a list in two equal parts, reversing the first part. If the length is odd, the first
--|   part will be one element longer.
-- skip: runtime implementation of `List.mergeSort`

--| def List.MergeSort.Internal.splitRevInTwo'.{u_1} {α : Type u_1} {n : Nat}
--|    (l : { l // l.length = n }) :
--|    { l // l.length = n / 2 } × { l // l.length = (n + 1) / 2 }
--|   Split a list in two equal parts, reversing the first part. If the length is odd, the second
--|   part will be one element longer.
-- skip: runtime implementation of `List.mergeSort`

--| def List.MergeSort.Internal.mergeSortTR₂.{u_1} {α : Type u_1} (l : List α)
--|    (le : α → α → Bool := by exact fun a b => a ≤ b) : List α
--|   Faster version of `mergeSortTR`, which avoids unnecessary list reversals.
-- skip: runtime implementation of `List.mergeSort`

/-! ## Tags of operations not declared in this module -/
