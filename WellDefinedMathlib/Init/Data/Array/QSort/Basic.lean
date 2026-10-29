module

public import Init.Data.Array.QSort.Basic
import all Init.Data.Array.QSort.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Ord.Basic
public import WellDefinedMathlib.Init.Data.Vector.Basic

/-!
# Well-definedness tags for `Init.Data.Array.QSort.Basic`

Mirror of `Init.Data.Array.QSort.Basic` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Init.Data.Array.QSort.Basic`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Array.qpartition.{u_1} {α : Type u_1} {n : Nat} (as : Vector α n) (lt : α → α → Bool)
--|    (lo hi : Nat) (w : lo ≤ hi := by omega) (hlo : lo < n := by omega)
--|    (hhi : hi < n := by omega) : { m // lo ≤ m ∧ m ≤ hi } × Vector α n
--|   Internal implementation of `Array.qsort`.
--|
--|   `qpartition as lt lo hi hlo hhi` returns a pair `(⟨m, h₁, h₂⟩, as')` where `as'` is a
--|   permutation of `as` and `m` is a number such that:
--|   - `lo ≤ m`
--|   - `m < n`
--|   - `∀ i, lo ≤ i → i < m → lt as[i] as[m]`
--|   …
-- total

--| def Array.qsort.{u_1} {α : Type u_1} (as : Array α)
--|    (lt : α → α → Bool := by exact (· < ·)) (lo : Nat := 0) (hi : Nat := as.size - 1) :
--|    Array α
--|   In-place quicksort.
--|
--|   `qsort as lt lo hi` sorts the subarray `as[lo...=hi]` in-place using `lt` to compare elements.
-- total

--| def Array.qsortOrd.{u_1} {α : Type u_1} [ord : Ord α] (xs : Array α) : Array α
--|   Sort an array using `compare` to compare elements.
-- total

/-! ## Tags of operations not declared in this module -/
