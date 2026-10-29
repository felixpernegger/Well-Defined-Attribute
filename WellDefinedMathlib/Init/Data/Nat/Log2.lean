module

public import Init.Data.Nat.Log2
import all Init.Data.Nat.Log2
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.GetLit

/-!
# Well-definedness tags for `Init.Data.Nat.Log2`

Mirror of `Init.Data.Nat.Log2` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Nat.Log2`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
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
