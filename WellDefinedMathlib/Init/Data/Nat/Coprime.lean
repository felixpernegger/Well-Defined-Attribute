module

public import Init.Data.Nat.Coprime
import all Init.Data.Nat.Coprime
public import WellDefined
public import WellDefinedMathlib.Init.Data.Nat.Gcd

/-!
# Well-definedness tags for `Init.Data.Nat.Coprime`

Mirror of `Init.Data.Nat.Coprime` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Nat.Coprime`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.Coprime (m n : Nat) : Prop
--|   `m` and `n` are coprime, or relatively prime, if their `gcd` is 1.
-- total

/-! ## Tags of operations not declared in this module -/
