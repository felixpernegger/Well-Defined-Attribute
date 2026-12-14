module

public import Init.Data.Nat.PowMod
public import WellDefined
public import WellDefinedMathlib.Init.Data.Int.DivMod.Basic
public import WellDefinedMathlib.Init.Data.Nat.Log2

/-!
# Well-definedness tags for `Init.Data.Nat.PowMod`

The tags that can first be stated in `Init.Data.Nat.PowMod` (see `scripts/mirror.py`). The imports
and the `--|` lines (the signature and the docstring of the declaration tagged below them) are
generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Nat.powMod (b e m : Nat) : Nat
--|   Computes `b ^ e % m` by square-and-multiply, reducing modulo `m` at each step so that no
--|   intermediate value exceeds the square of the larger of `b` and `m`.
--|
--|   Because `Nat.mod` satisfies `n % 0 = n`, `powMod b e 0` is `b ^ e`. That case is the exception
--|   to the bound above: there the intermediates are as large as the result.
--|
--|   `powMod` is not definitionally equal to `b ^ e % m`. Concrete exponents reduce in `O(log e)`
--|   …
-- Questionable: `b ^ e % m`, with the junk value of `%` at `m = 0`.
-- trusted: false obligation, the body needs `2 ∣ e` (via `Nat.div`), not just `m ≠ 0`
declare_well_defined trusted (b e m : Nat) : Nat.powMod b e m if m ≠ 0

/-! ## Tags of operations not declared in this module -/
