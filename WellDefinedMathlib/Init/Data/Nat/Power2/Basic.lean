module

public import Init.Data.Nat.Power2.Basic
import all Init.Data.Nat.Power2.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Bool
public import WellDefinedMathlib.Init.Data.Prod

/-!
# Well-definedness tags for `Init.Data.Nat.Power2.Basic`

Mirror of `Init.Data.Nat.Power2.Basic` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Init.Data.Nat.Power2.Basic`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.nextPowerOfTwo (n : Nat) : Nat
--|   Returns the least power of two that's greater than or equal to `n`.
--|
--|   Examples:
--|   * `Nat.nextPowerOfTwo 0 = 1`
--|   * `Nat.nextPowerOfTwo 1 = 1`
--|   * `Nat.nextPowerOfTwo 2 = 2`
--|   * `Nat.nextPowerOfTwo 3 = 4`
--|   * `Nat.nextPowerOfTwo 5 = 8`
-- total

--| def Nat.isPowerOfTwo (n : Nat) : Prop
--|   A natural number `n` is a power of two if there exists some `k : Nat` such that `n = 2 ^ k`.
-- total

/-! ## Tags of operations not declared in this module -/
