module

public import Init.Data.List.Sort.Basic
import all Init.Data.List.Sort.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Fin.Lemmas
public import WellDefinedMathlib.Init.Data.Function
public import WellDefinedMathlib.Init.Data.List.Attach
public import WellDefinedMathlib.Init.Data.List.Impl

/-!
# Well-definedness tags for `Init.Data.List.Sort.Basic`

Mirror of `Init.Data.List.Sort.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.List.Sort.Basic`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def List.merge.{u_1} {α : Type u_1} (xs ys : List α)
--|    (le : α → α → Bool := by exact fun a b => a ≤ b) : List α
--|   Merges two lists, using `le` to select the first element of the resulting list if both are
--|   non-empty.
--|
--|   If both input lists are sorted according to `le`, then the resulting list is also sorted
--|   according to `le`. `O(|xs| + |ys|)`.
--|
--|   This implementation is not tail-recursive, but it is replaced at runtime by a proven-
--|   equivalent tail-recursive merge.
-- total

--| def List.MergeSort.Internal.splitInTwo.{u_1} {α : Type u_1} {n : Nat}
--|    (l : { l // l.length = n }) :
--|    { l // l.length = (n + 1) / 2 } × { l // l.length = n / 2 }
--|   Split a list in two equal parts. If the length is odd, the first part will be one element
--|   longer.
--|
--|   This is an implementation detail of `mergeSort`.
-- total

--| def List.mergeSort.{u_1} {α : Type u_1} (xs : List α)
--|    (le : α → α → Bool := by exact fun a b => a ≤ b) : List α
--|   A stable merge sort.
--|
--|   This function is a simplified implementation that's designed to be easy to reason about,
--|   rather than for efficiency. In particular, it uses the non-tail-recursive `List.merge`
--|   function and traverses lists unnecessarily.
--|
--|   It is replaced at runtime by an efficient implementation that has been proven to be
--|   equivalent.
-- total

--| def List.zipIdxLE.{u_1} {α : Type u_1} (le : α → α → Bool) (a b : α × Nat) : Bool
--|   Given an ordering relation `le : α → α → Bool`, construct the lexicographic ordering on `α ×
--|   Nat`. which first compares the first components using `le`, but if these are equivalent (in
--|   the sense `le a.2 b.2 && le b.2 a.2`) then compares the second components using `≤`.
--|
--|   This function is only used in stating the stability properties of `mergeSort`.
-- total

/-! ## Tags of operations not declared in this module -/
