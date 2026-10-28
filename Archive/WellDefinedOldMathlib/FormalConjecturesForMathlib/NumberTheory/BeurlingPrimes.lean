import FormalConjecturesForMathlib.NumberTheory.BeurlingPrimes
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Finsupp.Basic
import WellDefinedOldMathlib.Mathlib.Algebra.Field.Defs
import WellDefinedOldMathlib.Mathlib.Algebra.GroupWithZero.WithZero
import WellDefinedOldMathlib.Mathlib.Data.NNRat.Defs
import WellDefinedOldMathlib.Mathlib.Data.PNat.Notation
import WellDefinedOldMathlib.Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.BeurlingPrimes`

Mirror of `FormalConjecturesForMathlib.NumberTheory.BeurlingPrimes` (see `Archive/scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.BeurlingPrimes`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def IsBeurlingPrimes (a : ℕ → ℝ) : Prop
--|   A sequence of real numbers `1 < a 0 < a 1 < ...` is called a set of Beurling prime numbers if
--|   it tends to infinity.
-- total

--| def beurlingInteger (a : ℕ → ℝ) (k : ℕ →₀ ℕ) : ℝ
--|   A Beurling integer is a number of the form `∏ i, (a i) ^ (k i)` for a given sequence `a` and a
--|   finitely-supported sequence of naturals `k`.
-- total

--| def BeurlingIntegers (a : ℕ → ℝ) : Set ℝ
--|   The set of Beurling integers are numbers of the form `∏ i, (a i) ^ (k i)`, where `k` has
--|   finite support.
-- total

/-! ## Tags of operations not declared in this module -/
