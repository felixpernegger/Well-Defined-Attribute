import Init.Data.Vector.FinRange
import WellDefinedOld
import WellDefinedOldMathlib.Init.Data.Vector.OfFn

/-!
# Well-definedness tags for `Init.Data.Vector.FinRange`

Mirror of `Init.Data.Vector.FinRange` (see `Archive/scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.Vector.FinRange`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Vector.finRange (n : Nat) : Vector (Fin n) n
--|   `finRange n` is the vector of all elements of `Fin n` in order.
-- total

/-! ## Tags of operations not declared in this module -/
