module

public import Init.Data.Rat.Basic
import all Init.Data.Rat.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Int.Bitwise.Basic
public import WellDefinedMathlib.Init.Data.Int.Repr
public import WellDefinedMathlib.Init.Data.Nat.Bitwise.Lemmas
public import WellDefinedMathlib.Init.Data.Nat.Coprime

/-!
# Well-definedness tags for `Init.Data.Rat.Basic`

Mirror of `Init.Data.Rat.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Rat.Basic`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def instHashableRat.hash : Rat → UInt64
-- skip: hashing

--| def instDecidableEqRat.decEq (x✝ x✝¹ : Rat) : Decidable (x✝ = x✝¹)
-- total

--| def Rat.maybeNormalize (num : Int) (den g : Nat) (dvd_num : ↑g ∣ num) (dvd_den : g ∣ den)
--|    (den_nz : den / g ≠ 0) (reduced : (num / ↑g).natAbs.Coprime (den / g)) : Rat
--|   Auxiliary definition for `Rat.normalize`. Constructs `num / den` as a rational number,
--|   dividing both `num` and `den` by `g` (which is the gcd of the two) if it is not 1.
-- total

--| def Rat.normalize (num : Int) (den : Nat := 1) (den_nz : den ≠ 0 := by decide) : Rat
--|   Construct a normalized `Rat` from a numerator and nonzero denominator. This is a "smart
--|   constructor" that divides the numerator and denominator by the gcd to ensure that the
--|   resulting rational number is normalized.
-- total

--| def mkRat (num : Int) (den : Nat) : Rat
--|   Construct a rational number from a numerator and denominator. This is a "smart constructor"
--|   that divides the numerator and denominator by the gcd to ensure that the resulting rational
--|   number is normalized, and returns zero if `den` is zero.
-- `mkRat n 0 = 0`.
declare_well_defined (num : Int) (den : Nat) : mkRat num den if den ≠ 0

--| def Rat.ofInt (num : Int) : Rat
--|   Embedding of `Int` in the rational numbers.
-- total

--| instance Rat.instNatCast : NatCast Rat

--| instance Rat.instIntCast : IntCast Rat

--| instance Rat.instOfNat {n : Nat} : OfNat Rat n

--| def Rat.isInt (a : Rat) : Bool
--|   Is this rational number integral?
-- total

--| def Rat.divInt : Int → Int → Rat
--|   Form the quotient `n / d` where `n d : Int`.
-- `n /. 0 = 0`.
declare_well_defined (n d : Int) : Rat.divInt n d if d ≠ 0

--| def Rat.ofScientific (m : Nat) (s : Bool) (e : Nat) : Rat
--|   Implements "scientific notation" `123.4e-5` for rational numbers. (This definition is
--|   `@[irreducible]` because you don't want to unfold it. Use `Rat.ofScientific_def`,
--|   `Rat.ofScientific_true_def`, or `Rat.ofScientific_false_def` instead.)
-- total

--| instance Rat.instOfScientific : OfScientific Rat

--| def Rat.blt (a b : Rat) : Bool
--|   Rational number strictly less than relation, as a `Bool`.
-- total

--| instance Rat.instLT : LT Rat

--| instance Rat.instLE : LE Rat

--| instance Rat.instMin : Min Rat

--| instance Rat.instMax : Max Rat

--| def Rat.mul (a b : Rat) : Rat
--|   Multiplication of rational numbers. (This definition is `@[irreducible]` because you don't
--|   want to unfold it. Use `Rat.mul_def` instead.)
-- total

--| instance Rat.instMul : Mul Rat

--| def Rat.inv (a : Rat) : Rat
--|   The inverse of a rational number. Note: `inv 0 = 0`. (This definition is `@[irreducible]`
--|   because you don't want to unfold it. Use `Rat.inv_def` instead.)
-- `inv 0 = 0`.
declare_well_defined (a : Rat) : Rat.inv a if a ≠ 0

--| instance Rat.instInv : Inv Rat

--| def Rat.pow (q : Rat) (n : Nat) : Rat
-- total

--| instance Rat.instPowNat : Pow Rat Nat

--| def Rat.zpow (q : Rat) (i : Int) : Rat
-- A negative power of `0` is `0⁻¹ = 0`.
declare_well_defined (q : Rat) (i : Int) : Rat.zpow q i if q ≠ 0 ∨ 0 ≤ i by
  have hq : q ≠ 0 := h_wd.resolve_right (by omega)
  clear h
  induction n with
  | zero => simpa [Rat.pow_succ, Rat.pow_zero, Rat.one_mul] using hq
  | succ k ih => rw [Rat.pow_succ]; exact fun e => (Rat.mul_eq_zero.1 e).elim ih hq

--| instance Rat.instPowInt : Pow Rat Int

--| def Rat.div : Rat → Rat → Rat
--|   Division of rational numbers. Note: `div a 0 = 0`.
-- `div a 0 = 0`.
declare_well_defined (a b : Rat) : Rat.div a b if b ≠ 0

--| instance Rat.instDiv : Div Rat

--| def Rat.add (a b : Rat) : Rat
--|   Addition of rational numbers. (This definition is `@[irreducible]` because you don't want to
--|   unfold it. Use `Rat.add_def` instead.)
-- total

--| instance Rat.instAdd : Add Rat

--| def Rat.neg (a : Rat) : Rat
--|   Negation of rational numbers.
-- total

--| instance Rat.instNeg : Neg Rat

--| def Rat.sub (a b : Rat) : Rat
--|   Subtraction of rational numbers. (This definition is `@[irreducible]` because you don't want
--|   to unfold it. Use `Rat.sub_def` instead.)
-- total

--| instance Rat.instSub : Sub Rat

--| def Rat.floor (a : Rat) : Int
--|   The floor of a rational number `a` is the largest integer less than or equal to `a`.
-- total

--| def Rat.ceil (a : Rat) : Int
--|   The ceiling of a rational number `a` is the smallest integer greater than or equal to `a`.
-- total

--| def Rat.abs (a : Rat) : Rat
--|   The absolute value of a rational number `a` is `a` if `a ≥ 0` and `-a` if `a ≤ 0`.
-- total

/-! ## Tags of operations not declared in this module -/
