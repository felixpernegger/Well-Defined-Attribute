module

public import Init.Data.Array.FinRange
import all Init.Data.Array.FinRange
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.OfFn

/-!
# Well-definedness tags for `Init.Data.Array.FinRange`

Mirror of `Init.Data.Array.FinRange` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.Array.FinRange`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Array.finRange (n : Nat) : Array (Fin n)
--|   Returns an array of all elements of `Fin n` in order, starting at `0`.
--|
--|   Examples:
--|   * `Array.finRange 0 = (#[] : Array (Fin 0))`
--|   * `Array.finRange 2 = (#[0, 1] : Array (Fin 2))`
-- total

/-! ## Tags of operations not declared in this module -/
