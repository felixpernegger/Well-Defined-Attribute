module

public import Init.Data.Bool
import all Init.Data.Bool
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.GetLit

/-!
# Well-definedness tags for `Init.Data.Bool`

Mirror of `Init.Data.Bool` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Bool`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev Bool.xor : Bool → Bool → Bool
--|   Boolean “exclusive or”. `xor x y` can be written `x ^^ y`.
--|
--|   `x ^^ y` is `true` when precisely one of `x` or `y` is `true`. Unlike `and` and `or`, it does
--|   not have short-circuiting behavior, because one argument's value never determines the final
--|   value. Also unlike `and` and `or`, there is no commonly-used corresponding propositional
--|   connective.
--|
--|   …
-- total

--| instance Bool.instLE : LE Bool

--| instance Bool.instLT : LT Bool

--| instance Bool.instMax : Max Bool

--| instance Bool.instMin : Min Bool

--| def Bool.toNat (b : Bool) : Nat
--|   Converts `true` to `1` and `false` to `0`.
-- total

--| def Bool.toInt (b : Bool) : Int
--|   Converts `true` to `1` and `false` to `0`.
-- total

--| def boolPredToPred.{u_1} {α : Sort u_1} : Coe (α → Bool) (α → Prop)
--|   This should not be turned on globally as an instance because it degrades performance in
--|   Mathlib, but may be used locally.
-- total

--| def boolRelToRel.{u_1} {α : Sort u_1} : Coe (α → α → Bool) (α → α → Prop)
--|   This should not be turned on globally as an instance because it degrades performance in
--|   Mathlib, but may be used locally.
-- total

--| abbrev Bool.and' (a b : Bool) : Bool
--|   This used to be a variant of `Bool.and` with better kernel behavior, but `Bool.and` was
--|   redefined to have this kernel-efficient definition.
-- total

--| abbrev Bool.or' (a b : Bool) : Bool
--|   This used to be a variant of `Bool.or` with better kernel behavior, but `Bool.or` was
--|   redefined to have this kernel-efficient definition.
-- total

--| abbrev Bool.not' (a : Bool) : Bool
--|   This used to be a variant of `Bool.not` with better kernel behavior, but `Bool.not` was
--|   redefined to have this kernel-efficient definition.
-- total

/-! ## Tags of operations not declared in this module -/
