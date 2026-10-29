module

public import Mathlib.Data.Nat.Digits.Defs
import all Mathlib.Data.Nat.Digits.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorial.Basic
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Digits.Defs`

Mirror of `Mathlib.Data.Nat.Digits.Defs` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Nat.Digits.Defs`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.digitsAux0 : ℕ → List ℕ
--|   (Impl.) An auxiliary definition for `digits`, to help get the desired definitional unfolding.
-- skip: implementation detail of `Nat.digits` (base `0`)

--| def Nat.digitsAux1 (n : ℕ) : List ℕ
--|   (Impl.) An auxiliary definition for `digits`, to help get the desired definitional unfolding.
-- skip: implementation detail of `Nat.digits` (base `1`)

--| def Nat.digitsAux (b : ℕ) (h : 2 ≤ b) : ℕ → List ℕ
--|   (Impl.) An auxiliary definition for `digits`, to help get the desired definitional unfolding.
-- total

--| def Nat.digits : ℕ → ℕ → List ℕ
--|   `digits b n` gives the digits, in little-endian order, of a natural number `n` in a specified
--|   base `b`.
--|
--|   In any base, we have `ofDigits b L = L.foldr (fun x y ↦ x + b * y) 0`.
--|   * For any `2 ≤ b`, we have `l < b` for any `l ∈ digits b n`, and the last digit is not zero.
--|   This uniquely specifies the behaviour of `digits b`.
--|   * For `b = 1`, we define `digits 1 n = List.replicate n 1`.
--|   …
-- Questionable: `digits 1 n = List.replicate n 1` and `digits 0 n = [n]` are documented, but
-- they are not expansions in a base.
declare_well_defined (b n : ℕ) : Nat.digits b n if 2 ≤ b

--| def Nat.ofDigits.{u_1} {α : Type u_1} [Semiring α] (b : α) : List ℕ → α
--|   `ofDigits b L` takes a list `L` of natural numbers, and interprets them as a number in
--|   semiring, as the little-endian digits in base `b`.
-- total

/-! ## Tags of operations not declared in this module -/
