module

public import Init.Data.String.Length
import all Init.Data.String.Length
public import WellDefined
public import WellDefinedMathlib.Init.Data.String.Basic

/-!
# Well-definedness tags for `Init.Data.String.Length`

Mirror of `Init.Data.String.Length` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.String.Length`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def String.length (b : String) : Nat
--|   Returns the length of a string in Unicode code points.
--|
--|   Examples:
--|   * `"".length = 0`
--|   * `"abc".length = 3`
--|   * `"L∃∀N".length = 4`
-- total

/-! ## Tags of operations not declared in this module -/
