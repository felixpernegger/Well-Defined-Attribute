module

public import Init.Data.Rat.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Fin.Lemmas
public import WellDefinedMathlib.Init.Data.List.BasicAux
public import WellDefinedMathlib.Init.Data.Option.BasicAux

/-!
# Well-definedness tags for `Init.Data.Rat.Basic`

The tags that can first be stated in `Init.Data.Rat.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (the signature and the docstring of the declaration tagged below them) are
generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def mkRat (num : Int) (den : Nat) : Rat
--|   Construct a rational number from a numerator and denominator. This is a "smart constructor"
--|   that divides the numerator and denominator by the gcd to ensure that the resulting rational
--|   number is normalized, and returns zero if `den` is zero.
-- `mkRat n 0 = 0`.
declare_well_defined (num : Int) (den : Nat) : mkRat num den if den ≠ 0

--| def Rat.divInt : Int → Int → Rat
--|   Form the quotient `n / d` where `n d : Int`.
-- `n /. 0 = 0`.
declare_well_defined (n d : Int) : Rat.divInt n d if d ≠ 0

--| def Rat.inv (a : Rat) : Rat
--|   The inverse of a rational number. Note: `inv 0 = 0`. (This definition is `@[irreducible]`
--|   because you don't want to unfold it. Use `Rat.inv_def` instead.)
-- `inv 0 = 0`.
declare_well_defined (a : Rat) : Rat.inv a if a ≠ 0

--| def Rat.zpow (q : Rat) (i : Int) : Rat
-- A negative power of `0` is `0⁻¹ = 0`.
declare_well_defined (q : Rat) (i : Int) : Rat.zpow q i if q ≠ 0 ∨ 0 ≤ i by
  have hq : q ≠ 0 := h_wd.resolve_right (by omega)
  clear h
  induction n with
  | zero => simpa [Rat.pow_succ, Rat.pow_zero, Rat.one_mul] using hq
  | succ k ih => rw [Rat.pow_succ]; exact fun e => (Rat.mul_eq_zero.1 e).elim ih hq

--| def Rat.div : Rat → Rat → Rat
--|   Division of rational numbers. Note: `div a 0 = 0`.
-- `div a 0 = 0`.
declare_well_defined (a b : Rat) : Rat.div a b if b ≠ 0

/-! ## Tags of operations not declared in this module -/
