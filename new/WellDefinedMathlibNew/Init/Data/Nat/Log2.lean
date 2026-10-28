import Init.Data.Nat.Log2
import WellDefined
import WellDefinedMathlibNew.Init.Data.Array.GetLit

/-!
# Well-definedness tags for `Init.Data.Nat.Log2`

Mirror of `Init.Data.Nat.Log2` (see `new/scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Nat.Log2`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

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
declare_well_defined trusted (n : Nat) : Nat.log2 n if n ≠ 0

/-! ## Tags of operations not declared in this module -/
