module

public import Init.Data.Nat.Gcd
import all Init.Data.Nat.Gcd
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.GetLit

/-!
# Well-definedness tags for `Init.Data.Nat.Gcd`

Mirror of `Init.Data.Nat.Gcd` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Nat.Gcd`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.gcd (m n : Nat) : Nat
--|   Computes the greatest common divisor of two natural numbers. The GCD of two natural numbers is
--|   the largest natural number that evenly divides both.
--|
--|   In particular, the GCD of a number and `0` is the number itself.
--|
--|   This reference implementation via the Euclidean algorithm is overridden in both the kernel and
--|   the compiler to efficiently evaluate using arbitrary-precision arithmetic. The definition
--|   …
-- `gcd 0 0 = 0` is the generator of the ideal `(0, 0)`, not junk.
-- total

--| def Nat.dvdProdDvdOfDvdProd {k m n : Nat} (h : k ∣ m * n) :
--|    { d // k = d.fst.val * d.snd.val }
--|   Represent a divisor of `m * n` as a product of a divisor of `m` and a divisor of `n`.
-- total

/-! ## Tags of operations not declared in this module -/
