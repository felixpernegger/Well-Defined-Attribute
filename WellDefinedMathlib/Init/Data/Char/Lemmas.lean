module

public import Init.Data.Char.Lemmas
import all Init.Data.Char.Lemmas
public import WellDefined
public import WellDefinedMathlib.Init.Data.Rat.Lemmas

/-!
# Well-definedness tags for `Init.Data.Char.Lemmas`

Mirror of `Init.Data.Char.Lemmas` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Char.Lemmas`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance Char.leTrans : Trans (fun x1 x2 ↦ x1 ≤ x2) (fun x1 x2 ↦ x1 ≤ x2) fun x1 x2 ↦ x1 ≤ x2

--| instance Char.ltTrans : Trans (fun x1 x2 ↦ x1 < x2) (fun x1 x2 ↦ x1 < x2) fun x1 x2 ↦ x1 < x2

--| def Char.notLTTrans :
--|    Trans (fun x1 x2 ↦ ¬x1 < x2) (fun x1 x2 ↦ ¬x1 < x2) fun x1 x2 ↦ ¬x1 < x2
-- total

/-! ## Tags of operations not declared in this module -/
