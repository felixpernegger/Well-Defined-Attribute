import Init.Data.Int.Repr
import WellDefinedOld
import WellDefinedMathlib.Init.Data.Fin.Lemmas
import WellDefinedMathlib.Init.Data.Function
import WellDefinedMathlib.Init.Data.Option.Lemmas

/-!
# Well-definedness tags for `Init.Data.Int.Repr`

Mirror of `Init.Data.Int.Repr` (see `old/scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Int.Repr`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Int.repr : Int → String
--|   Returns the decimal string representation of an integer.
-- total

/-! ## Tags of operations not declared in this module -/
