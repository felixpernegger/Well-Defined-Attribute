module

public import Init.Data.Array.Set
import all Init.Data.Array.Set
public import WellDefined
public import WellDefinedMathlib.Init.Prelude

/-!
# Well-definedness tags for `Init.Data.Array.Set`

Mirror of `Init.Data.Array.Set` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Array.Set`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Array.set.{u_1} {α : Type u_1} (xs : Array α) (i : Nat) (v : α)
--|    (h : i < xs.size := by get_elem_tactic) : Array α
--|   Replaces the element at a given index in an array.
--|
--|   No bounds check is performed, but the function requires a proof that the index is in bounds.
--|   This proof can usually be omitted, and will be synthesized automatically.
--|
--|   The array is modified in-place if there are no other references to it.
--|
--|   …
-- total

--| def Array.setIfInBounds.{u_1} {α : Type u_1} (xs : Array α) (i : Nat) (v : α) : Array α
--|   Replaces the element at the provided index in an array. The array is returned unmodified if
--|   the index is out of bounds.
--|
--|   The array is modified in-place if there are no other references to it.
--|
--|   Examples:
--|   * `#[0, 1, 2].setIfInBounds 1 5 = #[0, 5, 2]`
--|   …
-- Questionable: an out-of-bounds index documentedly leaves the array unchanged.
declare_well_defined {α : Type _} (xs : Array α) (i : Nat) (v : α) : xs.setIfInBounds i v if
    i < xs.size

--| def Array.set!.{u_1} {α : Type u_1} (xs : Array α) (i : Nat) (v : α) : Array α
--|   Set an element in an array, or panic if the index is out of bounds.
--|
--|   This will perform the update destructively provided that `a` has a reference count of 1 when
--|   called.
-- Panics (value: the input) out of bounds.
declare_well_defined {α : Type _} (xs : Array α) (i : Nat) (v : α) : xs.set! i v if i < xs.size

/-! ## Tags of operations not declared in this module -/
