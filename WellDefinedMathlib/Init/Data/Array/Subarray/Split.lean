module

public import Init.Data.Array.Subarray.Split
import all Init.Data.Array.Subarray.Split
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.Subarray
public import WellDefinedMathlib.Init.Data.Bool
public import WellDefinedMathlib.Init.Data.Int.DivMod.Basic
public import WellDefinedMathlib.Init.Data.Nat.Gcd

/-!
# Well-definedness tags for `Init.Data.Array.Subarray.Split`

Mirror of `Init.Data.Array.Subarray.Split` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Init.Data.Array.Subarray.Split`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Subarray.drop.{u_1} {α : Type u_1} (arr : Subarray α) (i : Nat) : Subarray α
--|   Removes the first `i` elements of the subarray. If there are `i` or fewer elements, the
--|   resulting subarray is empty.
-- total

--| def Subarray.take.{u_1} {α : Type u_1} (arr : Subarray α) (i : Nat) : Subarray α
--|   Keeps only the first `i` elements of the subarray. If there are `i` or fewer elements, the
--|   resulting subarray is empty.
-- total

--| def Subarray.split.{u_1} {α : Type u_1} (s : Subarray α)
--|    (i : Fin (Std.Slice.size s).succ) : Subarray α × Subarray α
--|   Splits a subarray into two parts, the first of which contains the first `i` elements and the
--|   second of which contains the remainder.
-- total

/-! ## Tags of operations not declared in this module -/
