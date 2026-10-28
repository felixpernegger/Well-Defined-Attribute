import FormalConjecturesForMathlib.NumberTheory.Primitive
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedOldMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedOldMathlib.Mathlib.Data.Nat.Bits
import WellDefinedOldMathlib.Mathlib.Data.Nat.Factorization.Defs
import WellDefinedOldMathlib.Mathlib.NumberTheory.Divisors
import WellDefinedOldMathlib.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedOldMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.Primitive`

Mirror of `FormalConjecturesForMathlib.NumberTheory.Primitive` (see `Archive/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.Primitive`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Set.IsPrimitive (S : Set ℕ) (n : ℕ) : Prop
--|   An element `n` is *primitive* in a set `S ⊆ ℕ` if `n ∈ S` and no proper divisor of `n` is in
--|   `S`.
-- total

--| def Set.primitives (S : Set ℕ) : Set ℕ
--|   The set of primitive elements of `S`.
-- total

/-! ## Tags of operations not declared in this module -/
