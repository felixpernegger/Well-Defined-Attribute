module

public import Init.Data.Int.Bitwise.Basic
import all Init.Data.Int.Bitwise.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Int.Basic
public import WellDefinedMathlib.Init.Data.Nat.Bitwise.Basic

/-!
# Well-definedness tags for `Init.Data.Int.Bitwise.Basic`

Mirror of `Init.Data.Int.Bitwise.Basic` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Init.Data.Int.Bitwise.Basic`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Int.not : Int → Int
--|   Bitwise not, usually accessed via the `~~~` prefix operator.
--|
--|   Interprets the integer as an infinite sequence of bits in two's complement and complements
--|   each bit.
--|
--|   Examples:
--|   * `~~~(0 : Int) = -1`
--|   …
-- total

--| instance Int.instComplement : Complement Int

--| def Int.shiftRight : Int → Nat → Int
--|   Bitwise right shift, usually accessed via the `>>>` operator.
--|
--|   Interprets the integer as an infinite sequence of bits in two's complement and shifts the
--|   value to the right.
--|
--|   Examples:
--|   * `( 0b0111 : Int) >>> 1 =  0b0011`
--|   …
-- total

--| instance Int.instHShiftRightNat : HShiftRight Int Nat Int

--| def Int.shiftLeft : Int → Nat → Int
--|   Bitwise left shift, usually accessed via the `<<<` operator.
--|
--|   Examples:
--|   * `1 <<< 2 = 4`
--|   * `1 <<< 3 = 8`
--|   * `0 <<< 3 = 0`
--|   * `0xf1 <<< 4 = 0xf10`
--|   * `(-1) <<< 3 = -8`
-- total

--| instance Int.instHShiftLeftNat : HShiftLeft Int Nat Int

/-! ## Tags of operations not declared in this module -/
