module

public import Init.Data.Nat.Log2
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.Basic

/-!
# Well-definedness tags for `Init.Data.Nat.Log2`

The tags that can first be stated in `Init.Data.Nat.Log2` (see `scripts/mirror.py`). The imports and
the `--|` lines (the signature and the docstring of the declaration tagged below them) are
generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Nat.log2 (n : Nat) : Nat
--|   Base-two logarithm of natural numbers. Returns `⌊max 0 (log₂ n)⌋`.
--|
--|   This function is overridden at runtime with an efficient implementation. This definition is
--|   the logical model.
--|
--|   Examples:
--|   * `Nat.log2 0 = 0`
--|   …
-- Questionable: `Nat.log2 0 = 0` is documented (`⌊max 0 (log₂ n)⌋`), but `log 0` is
-- undefined.
-- trusted: false obligation, the body needs `2 ∣ n` (via `Nat.div`), not just `n ≠ 0`
declare_well_defined trusted (n : Nat) : Nat.log2 n if n ≠ 0

/-! ## Tags of operations not declared in this module -/
