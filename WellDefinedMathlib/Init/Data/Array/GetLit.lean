module

public import Init.Data.Array.GetLit
import all Init.Data.Array.GetLit
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.Basic

/-!
# Well-definedness tags for `Init.Data.Array.GetLit`

Mirror of `Init.Data.Array.GetLit` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Array.GetLit`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev Array.getLit.{u} {α : Type u} {n : Nat} (xs : Array α) (i : Nat) (h₁ : xs.size = n)
--|    (h₂ : i < n) : α
-- total

--| def Array.toListLitAux.{u_1} {α : Type u_1} (xs : Array α) (n : Nat) (hsz : xs.size = n)
--|    (i : Nat) : i ≤ xs.size → List α → List α
-- total

--| def Array.toArrayLit.{u_1} {α : Type u_1} (xs : Array α) (n : Nat) (hsz : xs.size = n) :
--|    Array α
-- total

/-! ## Tags of operations not declared in this module -/
