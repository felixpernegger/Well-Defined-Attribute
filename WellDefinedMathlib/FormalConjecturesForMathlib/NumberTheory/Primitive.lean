module

public import FormalConjecturesForMathlib.NumberTheory.Primitive
import all FormalConjecturesForMathlib.NumberTheory.Primitive
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import WellDefinedMathlib.Mathlib.Data.Nat.Bits
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
public import WellDefinedMathlib.Mathlib.NumberTheory.Divisors
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.Primitive`

Mirror of `FormalConjecturesForMathlib.NumberTheory.Primitive` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.Primitive`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Set.IsPrimitive (S : Set ℕ) (n : ℕ) : Prop
--|   An element `n` is *primitive* in a set `S ⊆ ℕ` if `n ∈ S` and no proper divisor of `n` is in
--|   `S`.
-- total

--| def Set.primitives (S : Set ℕ) : Set ℕ
--|   The set of primitive elements of `S`.
-- total

/-! ## Tags of operations not declared in this module -/
