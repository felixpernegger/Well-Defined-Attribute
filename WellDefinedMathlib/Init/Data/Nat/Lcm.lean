module

public import Init.Data.Nat.Lcm
import all Init.Data.Nat.Lcm
public import WellDefined
public import WellDefinedMathlib.Init.Data.Nat.Lemmas

/-!
# Well-definedness tags for `Init.Data.Nat.Lcm`

Mirror of `Init.Data.Nat.Lcm` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Nat.Lcm`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.lcm (m n : Nat) : Nat
--|   The least common multiple of `m` and `n` is the smallest natural number that's evenly
--|   divisible by both `m` and `n`. Returns `0` if either `m` or `n` is `0`.
--|
--|   Examples:
--|   * `Nat.lcm 9 6 = 18`
--|   * `Nat.lcm 9 3 = 9`
--|   * `Nat.lcm 0 3 = 0`
--|   * `Nat.lcm 3 0 = 0`
-- `lcm m 0 = 0` is the least common multiple in the divisibility order.
-- total

/-! ## Tags of operations not declared in this module -/
