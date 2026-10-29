module

public import Mathlib.Data.Finset.Sym
import all Mathlib.Data.Finset.Sym
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Data.Finset.Lattice.Fold
public import WellDefinedMathlib.Mathlib.Data.Fintype.Card
public import WellDefinedMathlib.Mathlib.Data.Sym.Sym2

/-!
# Well-definedness tags for `Mathlib.Data.Finset.Sym`

Mirror of `Mathlib.Data.Finset.Sym` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Finset.Sym`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.sym2.{u_1} {α : Type u_1} (s : Finset α) : Finset (Sym2 α)
--|   `s.sym2` is the finset of all unordered pairs of elements from `s`. It is the image of `s ×ˢ
--|   s` under the quotient `α × α → Sym2 α`.
-- total

--| instance Sym2.instFintype.{u_1} {α : Type u_1} [Fintype α] : Fintype (Sym2 α)

--| def Finset.sym.{u_1} {α : Type u_1} [DecidableEq α] (s : Finset α) (n : ℕ) :
--|    Finset (Sym α n)
--|   Lifts a finset to `Sym α n`. `s.sym n` is the finset of all unordered tuples of cardinality
--|   `n` with elements in `s`.
-- total

--| def Finset.symInsertEquiv.{u_1} {α : Type u_1} {s : Finset α} {a : α} [DecidableEq α]
--|    {n : ℕ} (h : a ∉ s) : ↥((insert a s).sym n) ≃ (i : Fin (n + 1)) × ↥(s.sym (n - ↑i))
--|   If `a` does not belong to the finset `s`, then the `n`th symmetric power of `{a} ∪ s` is in
--|   1-1 correspondence with the disjoint union of the `n - i`th symmetric powers of `s`, for `0 ≤
--|   i ≤ n`.
-- total

/-! ## Tags of operations not declared in this module -/
