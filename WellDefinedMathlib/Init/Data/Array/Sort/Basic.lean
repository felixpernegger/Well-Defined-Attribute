module

public import Init.Data.Array.Sort.Basic
import all Init.Data.Array.Sort.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.Attach
public import WellDefinedMathlib.Init.Data.Array.Subarray.Split
public import WellDefinedMathlib.Init.Data.Int.Repr
public import WellDefinedMathlib.Init.Data.Range.Basic
public import WellDefinedMathlib.Init.Data.Range.Polymorphic.Basic

/-!
# Well-definedness tags for `Init.Data.Array.Sort.Basic`

Mirror of `Init.Data.Array.Sort.Basic` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Init.Data.Array.Sort.Basic`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Subarray.mergeSort.{u_1} {α : Type u_1} (xs : Subarray α)
--|    (le : α → α → Bool := by exact (· ≤ ·)) : Array α
-- total

--| def Array.mergeSort.{u_1} {α : Type u_1} (xs : Array α)
--|    (le : α → α → Bool := by exact (· ≤ ·)) : Array α
-- total

/-! ## Tags of operations not declared in this module -/
