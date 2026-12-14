module

public import Init.Data.Array.BinSearch
import all Init.Data.Array.BinSearch
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.Basic
public import WellDefinedMathlib.Init.Data.Int.DivMod.Basic

/-!
# Well-definedness tags for `Init.Data.Array.BinSearch`

The tags that can first be stated in `Init.Data.Array.BinSearch` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Array.binSearch {α : Type} (as : Array α) (k : α) (lt : α → α → Bool) (lo : Nat := 0)
--|    (hi : Nat := as.size - 1) : Option α
--|   Binary search for an element equivalent to `k` in the sorted array `as`. Returns the element
--|   from the array, if it is found, or `none` otherwise.
--|
--|   The array `as` must be sorted according to the comparison operator `lt`, which should be a
--|   total order.
--|
--|   The optional parameters `lo` and `hi` determine the region of the array indices to be
--|   searched. Both are inclusive, and default to searching the entire array.
-- Questionable: the array must be sorted by `lt` (documented, not checked).
declare_well_defined {α : Type} (as : Array α) (k : α) (lt : α → α → Bool) (lo hi : Nat) :
    as.binSearch k lt lo hi if as.toList.Pairwise fun a b ↦ lt b a = false

--| def Array.binSearchContains {α : Type} (as : Array α) (k : α) (lt : α → α → Bool)
--|    (lo : Nat := 0) (hi : Nat := as.size - 1) : Bool
--|   Binary search for an element equivalent to `k` in the sorted array `as`. Returns `true` if the
--|   element is found, or `false` otherwise.
--|
--|   The array `as` must be sorted according to the comparison operator `lt`, which should be a
--|   total order.
--|
--|   The optional parameters `lo` and `hi` determine the region of the array indices to be
--|   searched. Both are inclusive, and default to searching the entire array.
-- Questionable: the array must be sorted by `lt` (documented, not checked).
declare_well_defined {α : Type} (as : Array α) (k : α) (lt : α → α → Bool) (lo hi : Nat) :
    as.binSearchContains k lt lo hi if as.toList.Pairwise fun a b ↦ lt b a = false

--| def Array.binInsert.{u} {α : Type u} (lt : α → α → Bool) (as : Array α) (k : α) : Array α
--|   Inserts an element into a sorted array such that the resulting array is sorted. If the element
--|   is already present in the array, it is not inserted.
--|
--|   The ordering predicate `lt` should be a total order on elements, and the array `as` should be
--|   sorted with respect to `lt`.
--|
--|   `Array.binInsertM` is a more general operator that provides greater control over the handling
--|   …
-- Questionable: the array must be sorted by `lt` (documented, not checked).
declare_well_defined {α : Type _} (lt : α → α → Bool) (as : Array α) (k : α) :
    Array.binInsert lt as k if as.toList.Pairwise fun a b ↦ lt b a = false

/-! ## Tags of operations not declared in this module -/
