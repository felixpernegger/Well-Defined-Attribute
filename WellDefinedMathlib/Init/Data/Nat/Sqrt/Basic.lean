module

public import Init.Data.Nat.Sqrt.Basic
import all Init.Data.Nat.Sqrt.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Nat.Log2

/-!
# Well-definedness tags for `Init.Data.Nat.Sqrt.Basic`

Mirror of `Init.Data.Nat.Sqrt.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.Nat.Sqrt.Basic`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.sqrt (n : Nat) : Nat
--|   Integer square root function. Implemented via Newton's method.
-- total

--| def Nat.sqrt.iter (n guess : Nat) : Nat
--|   Auxiliary for `sqrt`. If `guess` is greater than the integer square root of `n`, returns the
--|   integer square root of `n`.
-- skip: implementation detail of `Nat.sqrt`

/-! ## Tags of operations not declared in this module -/
