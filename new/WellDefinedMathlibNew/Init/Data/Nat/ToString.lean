import Init.Data.Nat.ToString
import WellDefined
import WellDefinedMathlibNew.Init.Data.String.Length

/-!
# Well-definedness tags for `Init.Data.Nat.ToString`

Mirror of `Init.Data.Nat.ToString` (see `new/scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Nat.ToString`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.ofDigitChars (b : Nat) (l : List Char) (init : Nat) : Nat
--|   Transforms a list of characters into a natural number, *assuming that all characters are in
--|   the range from `'0'` to `'9'`*.
-- Only meaningful for decimal digits (documented assumption).
declare_well_defined trusted (b : Nat) (l : List Char) (init : Nat) : Nat.ofDigitChars b l init if
    ∀ c ∈ l, c.isDigit

/-! ## Tags of operations not declared in this module -/
