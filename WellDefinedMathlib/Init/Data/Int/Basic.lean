module

public import Init.Data.Int.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Prelude

/-!
# Well-definedness tags for `Init.Data.Int.Basic`

The tags that can first be stated in `Init.Data.Int.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (the signature and the docstring of the declaration tagged below them) are
generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Int.toNat : Int → Nat
--|   Converts an integer into a natural number. Negative numbers are converted to `0`.
--|
--|   Examples:
--|   * `(7 : Int).toNat = 7`
--|   * `(0 : Int).toNat = 0`
--|   * `(-7 : Int).toNat = 0`
-- Questionable: negative numbers are documentedly sent to `0`.
declare_well_defined (n : Int) : n.toNat if 0 ≤ n

/-! ## Tags of operations not declared in this module -/
