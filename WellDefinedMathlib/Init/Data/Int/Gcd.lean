module

public import Init.Data.Int.Gcd
import all Init.Data.Int.Gcd
public import WellDefined
public import WellDefinedMathlib.Init.Data.Nat.Lcm

/-!
# Well-definedness tags for `Init.Data.Int.Gcd`

Mirror of `Init.Data.Int.Gcd` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Int.Gcd`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Int.gcd (m n : Int) : Nat
--|   Computes the greatest common divisor of two integers as a natural number. The GCD of two
--|   integers is the largest natural number that evenly divides both. However, the GCD of a number
--|   and `0` is the number's absolute value.
--|
--|   This implementation uses `Nat.gcd`, which is overridden in both the kernel and the compiler to
--|   efficiently evaluate using arbitrary-precision arithmetic.
--|
--|   …
-- `gcd 0 0 = 0` is the generator of the ideal `(0, 0)`, not junk.
-- total

--| def Int.dvdProdDvdOfDvdProd {k m n : Int} (h : k ∣ m * n) :
--|    { d // k = d.fst.val * d.snd.val }
--|   Represent a divisor of `m * n` as a product of a divisor of `m` and a divisor of `n`.
-- total

--| def Int.lcm (m n : Int) : Nat
--|   Computes the least common multiple of two integers as a natural number. The LCM of two
--|   integers is the smallest natural number that's evenly divisible by the absolute values of
--|   both.
--|
--|   Examples:
--|   * `Int.lcm 9 6 = 18`
--|   * `Int.lcm 9 (-6) = 18`
--|   …
-- `lcm m 0 = 0` is the least common multiple in the divisibility order.
-- total

/-! ## Tags of operations not declared in this module -/
