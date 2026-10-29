module

public import Init.Data.List.SplitOn.Basic
import all Init.Data.List.SplitOn.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.List.Lemmas

/-!
# Well-definedness tags for `Init.Data.List.SplitOn.Basic`

Mirror of `Init.Data.List.SplitOn.Basic` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Init.Data.List.SplitOn.Basic`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def List.splitOnPPrepend.{u_1} {α : Type u_1} (p : α → Bool) (l acc : List α) :
--|    List (List α)
--|   Split a list at every element satisfying a predicate, and then prepend `acc.reverse` to the
--|   first element of the result.
--|
--|   * `[1, 1, 2, 3, 2, 4, 4].splitOnPPrepend (· == 2) [0, 5] = [[5, 0, 1, 1], [3], [4, 4]]`
-- total

--| def List.splitOnP.{u_1} {α : Type u_1} (p : α → Bool) (l : List α) : List (List α)
--|   Split a list at every element satisfying a predicate. The separators are not in the result.
--|
--|   Examples:
--|
--|   * `[1, 1, 2, 3, 2, 4, 4].splitOnP (· == 2) = [[1, 1], [3], [4, 4]]`
-- total

--| def List.splitOnP.go.{u_1} {α : Type u_1} (p : α → Bool) (l acc : List α) : List (List α)
-- total

--| def List.splitOnPTR.{u_1} {α : Type u_1} (p : α → Bool) (l : List α) : List (List α)
--|   Tail recursive version of `splitOnP`.
-- total

--| def List.splitOn.{u_1} {α : Type u_1} [BEq α] (a : α) (as : List α) : List (List α)
--|   Split a list at every occurrence of a separator element. The separators are not in the result.
--|
--|   Examples:
--|
--|   * `[1, 1, 2, 3, 2, 4, 4].splitOn 2 = [[1, 1], [3], [4, 4]]`
-- total

/-! ## Tags of operations not declared in this module -/
