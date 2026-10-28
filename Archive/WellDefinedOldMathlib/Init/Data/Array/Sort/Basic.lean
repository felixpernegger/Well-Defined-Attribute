import Init.Data.Array.Sort.Basic
import WellDefinedOld
import WellDefinedOldMathlib.Init.Data.Array.Attach
import WellDefinedOldMathlib.Init.Data.Array.Subarray.Split
import WellDefinedOldMathlib.Init.Data.Int.Repr
import WellDefinedOldMathlib.Init.Data.Range.Basic
import WellDefinedOldMathlib.Init.Data.Range.Polymorphic.Basic

/-!
# Well-definedness tags for `Init.Data.Array.Sort.Basic`

Mirror of `Init.Data.Array.Sort.Basic` (see `Archive/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Init.Data.Array.Sort.Basic`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Subarray.mergeSort.{u_1} {α : Type u_1} (xs : Subarray α)
--|    (le : α → α → Bool := by exact (· ≤ ·)) : Array α
-- total

--| def Array.mergeSort.{u_1} {α : Type u_1} (xs : Array α)
--|    (le : α → α → Bool := by exact (· ≤ ·)) : Array α
-- total

/-! ## Tags of operations not declared in this module -/
