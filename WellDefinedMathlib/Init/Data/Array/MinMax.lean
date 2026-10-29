module

public import Init.Data.Array.MinMax
import all Init.Data.Array.MinMax
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.Lemmas

/-!
# Well-definedness tags for `Init.Data.Array.MinMax`

Mirror of `Init.Data.Array.MinMax` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Array.MinMax`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Array.min.{u_1} {α : Type u_1} [Min α] (arr : Array α) (h : arr ≠ #[]) : α
--|   Returns the smallest element of a non-empty array.
--|
--|   Examples:
--|   * `#[4].min (by decide) = 4`
--|   * `#[1, 4, 2, 10, 6].min (by decide) = 1`
-- total

--| def Array.min?.{u_1} {α : Type u_1} [Min α] (arr : Array α) : Option α
--|   Returns the smallest element of the array if it is not empty, or `none` if it is empty.
--|
--|   Examples:
--|   * `#[].min? = none`
--|   * `#[4].min? = some 4`
--|   * `#[1, 4, 2, 10, 6].min? = some 1`
-- total

--| def Array.max.{u_1} {α : Type u_1} [Max α] (arr : Array α) (h : arr ≠ #[]) : α
--|   Returns the largest element of a non-empty array.
--|
--|   Examples:
--|   * `#[4].max (by decide) = 4`
--|   * `#[1, 4, 2, 10, 6].max (by decide) = 10`
-- total

--| def Array.max?.{u_1} {α : Type u_1} [Max α] (arr : Array α) : Option α
--|   Returns the largest element of the array if it is not empty, or `none` if it is empty.
--|
--|   Examples:
--|   * `#[].max? = none`
--|   * `#[4].max? = some 4`
--|   * `#[1, 4, 2, 10, 6].max? = some 10`
-- total

/-! ## Tags of operations not declared in this module -/
