module

public import Mathlib.Data.Nat.Digits.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Digits.Defs`

The tags that can first be stated in `Mathlib.Data.Nat.Digits.Defs` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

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

/-! ## Tags of operations not declared in this module -/
