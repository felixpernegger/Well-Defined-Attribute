import Init.Data.Nat.ToString
import WellDefinedOld
import WellDefinedMathlib.Init.Data.Int.Bitwise.Basic
import WellDefinedMathlib.Init.Data.Int.Gcd
import WellDefinedMathlib.Init.Data.Int.Repr
import WellDefinedMathlib.Init.Data.Nat.Bitwise.Lemmas
import WellDefinedMathlib.Init.Data.Nat.Coprime

/-!
# Well-definedness tags for `Init.Data.Nat.ToString`

Mirror of `Init.Data.Nat.ToString` (see `old/scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Nat.ToString`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.ofDigitChars (b : Nat) (l : List Char) (init : Nat) : Nat
--|   Transforms a list of characters into a natural number, *assuming that all characters are in
--|   the range from `'0'` to `'9'`*.
-- Only meaningful for decimal digits (documented assumption).
declare_well_defined (b : Nat) (l : List Char) (init : Nat) : Nat.ofDigitChars b l init if
    ∀ c ∈ l, c.isDigit

/-! ## Tags of operations not declared in this module -/
