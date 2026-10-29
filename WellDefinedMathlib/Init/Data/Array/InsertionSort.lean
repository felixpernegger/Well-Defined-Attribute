module

public import Init.Data.Array.InsertionSort
import all Init.Data.Array.InsertionSort
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.Basic

/-!
# Well-definedness tags for `Init.Data.Array.InsertionSort`

Mirror of `Init.Data.Array.InsertionSort` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Init.Data.Array.InsertionSort`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Array.insertionSort.{u_1} {α : Type u_1} (xs : Array α)
--|    (lt : α → α → Bool := by exact (· < ·)) : Array α
--|   Sorts an array using insertion sort.
--|
--|   The optional parameter `lt` specifies an ordering predicate. It defaults to `LT.lt`, which
--|   must be decidable to be used for sorting.
-- total

/-! ## Tags of operations not declared in this module -/
