module

public import Init.Data.List.FinRange
import all Init.Data.List.FinRange
public import WellDefined
public import WellDefinedMathlib.Init.Data.List.Monadic
public import WellDefinedMathlib.Init.Data.List.OfFn

/-!
# Well-definedness tags for `Init.Data.List.FinRange`

Mirror of `Init.Data.List.FinRange` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.List.FinRange`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def List.finRange (n : Nat) : List (Fin n)
--|   Lists all elements of `Fin n` in order, starting at `0`.
--|
--|   Examples:
--|   * `List.finRange 0 = ([] : List (Fin 0))`
--|   * `List.finRange 2 = ([0, 1] : List (Fin 2))`
-- total

/-! ## Tags of operations not declared in this module -/
