module

public import Init.Data.Nat.ToString
import all Init.Data.Nat.ToString
public import WellDefined
public import WellDefinedMathlib.Init.Data.String.Length

/-!
# Well-definedness tags for `Init.Data.Nat.ToString`

Mirror of `Init.Data.Nat.ToString` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Nat.ToString`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.ofDigitChars (b : Nat) (l : List Char) (init : Nat) : Nat
--|   Transforms a list of characters into a natural number, *assuming that all characters are in
--|   the range from `'0'` to `'9'`*.
-- Only meaningful for decimal digits (documented assumption).
-- trusted: false obligation, the body (a fold over `l`) needs `'0' ≤ c` for the fold's chars, which
-- `∀ c ∈ l, c.isDigit` is not connected to (goal has no hypothesis)
declare_well_defined trusted (b : Nat) (l : List Char) (init : Nat) : Nat.ofDigitChars b l init if
    ∀ c ∈ l, c.isDigit

/-! ## Tags of operations not declared in this module -/
