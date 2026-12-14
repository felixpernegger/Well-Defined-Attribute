module

public import Init.Data.Nat.Div.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Prelude

/-!
# Well-definedness tags for `Init.Data.Nat.Div.Basic`

The tags that can first be stated in `Init.Data.Nat.Div.Basic` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Nat.divExact (x y : Nat) (h : y ∣ x) : Nat
--|   Division of two divisible natural numbers. Division by `0` returns `0`.
--|
--|   This operation uses an optimized implementation, specialized for two divisible natural
--|   numbers.
--|
--|   This function is overridden at runtime with an efficient implementation. This definition is
--|   the logical model.
--|   …
-- `x / 0 = 0` for `x = 0`; `0 / 0` is junk.
declare_well_defined (x y : Nat) (h : y ∣ x) : Nat.divExact x y h if y ≠ 0

/-! ## Tags of operations not declared in this module -/

-- `Nat.div` is declared in `Init.Prelude`, but `∣` only here.
-- Questionable: rounding down and `a / 0 = 0` are documented, but only exact division is the
-- quotient.
declare_well_defined (a b : Nat) : Nat.div a b if [b ∣ a, b ≠ 0]
