module

public import Init.Data.Fin.Lemmas
public import WellDefined
public import WellDefinedMathlib.Init.Data.Nat.PowMod

/-!
# Well-definedness tags for `Init.Data.Fin.Lemmas`

The tags that can first be stated in `Init.Data.Fin.Lemmas` (see `scripts/mirror.py`). The imports
and the `--|` lines (the signature and the docstring of the declaration tagged below them) are
generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Fin.intCast {n : Nat} [NeZero n] (a : Int) : Fin n
-- Questionable: wraps around modulo `n` (documented); the junk is the wrap-around.
declare_well_defined {n : Nat} [NeZero n] (a : Int) : (Fin.intCast a : Fin n) if
    [0 ≤ a, a < (n : Int)]

--| def Fin.npow {n : Nat} (x : Fin n) (y : Nat) : Fin n
--|   Exponentiation on `Fin n`, computed by modular exponentiation so that the full power `x.val ^
--|   y` is never formed.
-- Questionable: wraps around modulo `n` (documented); the junk is the wrap-around.
declare_well_defined {n : Nat} (x : Fin n) (y : Nat) : Fin.npow x y if
    x.val ^ y < n

/-! ## Tags of operations not declared in this module -/
