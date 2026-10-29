module

public import Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Bitwise.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Nat.Div.Basic

/-!
# Well-definedness tags for `Init.Data.Nat.Bitwise.Basic`

Mirror of `Init.Data.Nat.Bitwise.Basic` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Init.Data.Nat.Bitwise.Basic`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.bitwise (f : Bool → Bool → Bool) (n m : Nat) : Nat
--|   A helper for implementing bitwise operators on `Nat`.
--|
--|   Each bit of the resulting `Nat` is the result of applying `f` to the corresponding bits of the
--|   input `Nat`s, up to the position of the highest set bit in either input.
-- total

--| def Nat.land : Nat → Nat → Nat
--|   Bitwise and. Usually accessed via the `&&&` operator.
--|
--|   Each bit of the resulting value is set if the corresponding bit is set in both of the inputs.
-- total

--| def Nat.lor : Nat → Nat → Nat
--|   Bitwise or. Usually accessed via the `|||` operator.
--|
--|   Each bit of the resulting value is set if the corresponding bit is set in at least one of the
--|   inputs.
-- total

--| def Nat.xor : Nat → Nat → Nat
--|   Bitwise exclusive or. Usually accessed via the `^^^` operator.
--|
--|   Each bit of the resulting value is set if the corresponding bit is set in exactly one of the
--|   inputs.
-- total

--| def Nat.shiftLeft : Nat → Nat → Nat
--|   Shifts the binary representation of a value left by the specified number of bits. Usually
--|   accessed via the `<<<` operator.
--|
--|   Examples:
--|   * `1 <<< 2 = 4`
--|   * `1 <<< 3 = 8`
--|   * `0 <<< 3 = 0`
--|   * `0xf1 <<< 4 = 0xf10`
-- total

--| def Nat.shiftRight : Nat → Nat → Nat
--|   Shifts the binary representation of a value right by the specified number of bits. Usually
--|   accessed via the `>>>` operator.
--|
--|   Examples:
--|   * `4 >>> 2 = 1`
--|   * `8 >>> 2 = 2`
--|   * `8 >>> 3 = 1`
--|   …
-- total

--| instance Nat.instAndOp : AndOp Nat

--| instance Nat.instOrOp : OrOp Nat

--| instance Nat.instXorOp : XorOp Nat

--| instance Nat.instShiftLeft : ShiftLeft Nat

--| instance Nat.instShiftRight : ShiftRight Nat

--| def Nat.testBit (m n : Nat) : Bool
--|   Returns `true` if the `(n+1)`th least significant bit is `1`, or `false` if it is `0`.
-- total

--| def Nat.hasNotBit (m n : Nat) : Prop
--|   Asserts that the `(n+1)`th least significant bit of `m` is not set.
--|
--|   (This definition is used by Lean internally for compact bitmaps.)
-- total

/-! ## Tags of operations not declared in this module -/
