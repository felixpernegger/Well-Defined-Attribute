module

public import Init.Data.Fin.Log2
import all Init.Data.Fin.Log2
public import WellDefined
public import WellDefinedMathlib.Init.Data.Nat.Log2

/-!
# Well-definedness tags for `Init.Data.Fin.Log2`

The tags that can first be stated in `Init.Data.Fin.Log2` (see `scripts/mirror.py`). The imports and
the `--|` lines (the signature and the docstring of the declaration tagged below them) are
generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Fin.log2 {m : Nat} (n : Fin m) : Fin m
--|   Logarithm base 2 for bounded numbers.
--|
--|   The resulting value is the same as that computed by `Nat.log2`. In particular, the result for
--|   `0` is `0`.
--|
--|   Examples:
--|   * `(8 : Fin 10).log2 = (3 : Fin 10)`
--|   …
-- Questionable: `log2 0 = 0` is documented, as for `Nat.log2`.
declare_well_defined {m : Nat} (n : Fin m) : Fin.log2 n if n.val ≠ 0

/-! ## Tags of operations not declared in this module -/
