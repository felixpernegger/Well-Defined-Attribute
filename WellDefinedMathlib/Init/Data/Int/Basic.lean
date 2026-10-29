module

public import Init.Data.Int.Basic
import all Init.Data.Int.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Cast
public import WellDefinedMathlib.Init.Data.Nat.Basic

/-!
# Well-definedness tags for `Init.Data.Int.Basic`

Mirror of `Init.Data.Int.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Int.Basic`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance instNatCastInt : NatCast Int

--| instance instOfNat {n : Nat} : OfNat Int n

--| def Int.negOfNat : Nat → Int
--|   Negation of natural numbers.
--|
--|   Examples:
--|   * `Int.negOfNat 6 = -6`
--|   * `Int.negOfNat 0 = 0`
-- total

--| def Int.neg (n : Int) : Int
--|   Negation of integers, usually accessed via the `-` prefix operator.
--|
--|   This function is overridden by the compiler with an efficient implementation. This definition
--|   is the logical model.
--|
--|   Examples:
--|   * `-(6 : Int) = -6`
--|   …
-- total

--| instance Int.instNegInt : Neg Int

--| def Int.subNatNat (m n : Nat) : Int
--|   Non-truncating subtraction of two natural numbers.
--|
--|   Examples:
--|   * `Int.subNatNat 5 2 = 3`
--|   * `Int.subNatNat 2 5 = -3`
--|   * `Int.subNatNat 0 13 = -13`
-- total

--| def Int.add (m n : Int) : Int
--|   Addition of integers, usually accessed via the `+` operator.
--|
--|   This function is overridden by the compiler with an efficient implementation. This definition
--|   is the logical model.
--|
--|   Examples:
--|   * `(7 : Int) + (6 : Int) = 13`
--|   * `(6 : Int) + (-6 : Int) = 0`
-- total

--| instance Int.instAdd : Add Int

--| def Int.mul (m n : Int) : Int
--|   Multiplication of integers, usually accessed via the `*` operator.
--|
--|   This function is overridden by the compiler with an efficient implementation. This definition
--|   is the logical model.
--|
--|   Examples:
--|   * `(63 : Int) * (6 : Int) = 378`
--|   …
-- total

--| instance Int.instMul : Mul Int

--| def Int.sub (m n : Int) : Int
--|   Subtraction of integers, usually accessed via the `-` operator.
--|
--|   This function is overridden by the compiler with an efficient implementation. This definition
--|   is the logical model.
--|
--|   Examples:
--|   * `(63 : Int) - (6 : Int) = 57`
--|   …
-- total

--| instance Int.instSub : Sub Int

--| def Int.le (a b : Int) : Prop
--|   Non-strict inequality of integers, usually accessed via the `≤` operator.
--|
--|   `a ≤ b` is defined as `b - a ≥ 0`, using `Int.NonNeg`.
-- total

--| instance Int.instLEInt : LE Int

--| def Int.lt (a b : Int) : Prop
--|   Strict inequality of integers, usually accessed via the `<` operator.
--|
--|   `a < b` when `a + 1 ≤ b`.
-- total

--| instance Int.instLTInt : LT Int

--| def Int.decEq (a b : Int) : Decidable (a = b)
--|   Decides whether two integers are equal. Usually accessed via the `DecidableEq Int` instance.
--|
--|   This function is overridden by the compiler with an efficient implementation. This definition
--|   is the logical model.
--|
--|   Examples:
--|   * `show (7 : Int) = (3 : Int) + (4 : Int) by decide`
--|   …
-- total

--| def Int.decNonneg (m : Int) : Decidable m.NonNeg
--|   Decides whether an integer is negative.
--|
--|   ```
--|   #eval (7 : Int).decNonneg.decide -- true
--|   #eval (0 : Int).decNonneg.decide -- true
--|   #eval ¬ (-7 : Int).decNonneg.decide -- true
--|   ```
--|   …
-- total

--| def Int.natAbs (m : Int) : Nat
--|   The absolute value of an integer is its distance from `0`.
--|
--|   This function is overridden by the compiler with an efficient implementation. This definition
--|   is the logical model.
--|
--|   Examples:
--|   * `(7 : Int).natAbs = 7`
--|   …
-- total

--| def Int.sign : Int → Int
--|   Returns the “sign” of the integer as another integer:
--|   * `1` for positive numbers,
--|   * `-1` for negative numbers, and
--|   * `0` for `0`.
--|
--|   Examples:
--|   * `Int.sign 34 = 1`
--|   …
-- total

--| def Int.toNat : Int → Nat
--|   Converts an integer into a natural number. Negative numbers are converted to `0`.
--|
--|   Examples:
--|   * `(7 : Int).toNat = 7`
--|   * `(0 : Int).toNat = 0`
--|   * `(-7 : Int).toNat = 0`
-- Questionable: negative numbers are documentedly sent to `0`.
declare_well_defined (n : Int) : n.toNat if 0 ≤ n

--| def Int.toNat? : Int → Option Nat
--|   Converts an integer into a natural number. Returns `none` for negative numbers.
--|
--|   Examples:
--|   * `(7 : Int).toNat? = some 7`
--|   * `(0 : Int).toNat? = some 0`
--|   * `(-7 : Int).toNat? = none`
-- total

--| instance Int.instDvd : Dvd Int

--| def Int.pow : Int → Nat → Int
--|   Power of an integer to a natural number, usually accessed via the `^` operator.
--|
--|   Examples:
--|   * `(2 : Int) ^ 4 = 16`
--|   * `(10 : Int) ^ 0 = 1`
--|   * `(0 : Int) ^ 10 = 0`
--|   * `(-7 : Int) ^ 3 = -343`
-- total

--| instance Int.instNatPow : NatPow Int

--| instance Int.instMin : Min Int

--| instance Int.instMax : Max Int

--| def Int.beq' (a b : Int) : Bool
--|   Equality predicate for kernel reduction.
-- total

--| def Int.ble' (a b : Int) : Bool
--|   `x ≤ y` for kernel reduction.
-- total

--| def Int.blt' (a b : Int) : Bool
--|   `x < y` for kernel reduction.
-- total

--| instance instIntCastInt : IntCast Int

--| def Int.cast.{u} {R : Type u} [IntCast R] : Int → R
--|   The canonical homomorphism `Int → R`. In most use cases, the target type will have a ring
--|   structure, and this homomorphism should be a ring homomorphism.
--|
--|   `IntCast` and `NatCast` exist to allow different libraries with their own types that can be
--|   notated as natural numbers to have consistent `simp` normal forms without needing to create
--|   coercion simplification sets that are aware of all combinations. Libraries should make it easy
--|   to work with `IntCast` where possible. For instance, in Mathlib there will be such a
--|   homomorphism (and thus an `IntCast R` instance) whenever `R` is an additive group with a `1`.
-- total

--| instance instCoeTailIntOfIntCast.{u_1} {R : Type u_1} [IntCast R] : CoeTail Int R

--| instance instCoeHTCTIntOfIntCast.{u_1} {R : Type u_1} [IntCast R] : CoeHTCT Int R

/-! ## Tags of operations not declared in this module -/
