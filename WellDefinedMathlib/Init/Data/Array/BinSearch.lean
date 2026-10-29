module

public import Init.Data.Array.BinSearch
import all Init.Data.Array.BinSearch
public import WellDefined
public import WellDefinedMathlib.Init.Data.Bool
public import WellDefinedMathlib.Init.Data.Int.DivMod.Basic
public import WellDefinedMathlib.Init.Data.Nat.Gcd

/-!
# Well-definedness tags for `Init.Data.Array.BinSearch`

Mirror of `Init.Data.Array.BinSearch` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.Array.BinSearch`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Array.binSearchAux.{u, v} {α : Type u} {β : Type v} (lt : α → α → Bool)
--|    (found : Option α → β) (as : Array α) (k : α) (lo : Fin (as.size + 1))
--|    (hi : Fin as.size) : ↑lo ≤ ↑hi → β
-- skip: implementation detail of `Array.binSearch`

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

--| def Array.binInsertM.{u, v} {α : Type u} {m : Type u → Type v} [Monad m]
--|    (lt : α → α → Bool) (merge : α → m α) (add : Unit → m α) (as : Array α) (k : α) :
--|    m (Array α)
--|   Inserts an element `k` into a sorted array `as` such that the resulting array is sorted.
--|
--|   The ordering predicate `lt` should be a total order on elements, and the array `as` should be
--|   sorted with respect to `lt`.
--|
--|   If an element that `lt` equates to `k` is already present in `as`, then `merge` is applied to
--|   the existing element to determine the value of that position in the resulting array. If no
--|   element equal to `k` is present, then `add` is used to determine the value to be inserted.
-- skip: monadic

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
