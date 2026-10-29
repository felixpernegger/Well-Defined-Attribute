module

public import Init.Data.Int.Repr
import all Init.Data.Int.Repr
public import WellDefined
public import WellDefinedMathlib.Init.Data.String.Defs

/-!
# Well-definedness tags for `Init.Data.Int.Repr`

Mirror of `Init.Data.Int.Repr` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Int.Repr`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Int.repr : Int → String
--|   Returns the decimal string representation of an integer.
-- total

/-! ## Tags of operations not declared in this module -/
