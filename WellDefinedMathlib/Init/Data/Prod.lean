module

public import Init.Data.Prod
import all Init.Data.Prod
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.GetLit

/-!
# Well-definedness tags for `Init.Data.Prod`

Mirror of `Init.Data.Prod` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Prod`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Prod.swap.{u_1, u_2} {α : Type u_1} {β : Type u_2} : α × β → β × α
--|   Swaps the elements in a pair.
--|
--|   Examples:
--|   * `(1, 2).swap = (2, 1)`
--|   * `("orange", -87).swap = (-87, "orange")`
-- total

/-! ## Tags of operations not declared in this module -/
