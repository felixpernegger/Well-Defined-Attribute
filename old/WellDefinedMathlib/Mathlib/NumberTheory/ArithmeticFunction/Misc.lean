import Mathlib.NumberTheory.ArithmeticFunction.Misc
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
import WellDefinedMathlib.Mathlib.NumberTheory.Divisors
import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs

/-!
# Well-definedness tags for `Mathlib.NumberTheory.ArithmeticFunction.Misc`

Mirror of `Mathlib.NumberTheory.ArithmeticFunction.Misc` (see `old/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.NumberTheory.ArithmeticFunction.Misc`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| def ArithmeticFunction.prodPrimeFactors.{u_1} {R : Type u_1} [CommMonoidWithZero R]
--|    (f : ℕ → R) : ArithmeticFunction R
--|   The map $n \mapsto \prod_{p \mid n} f(p)$ as an arithmetic function

--| def ArithmeticFunction.id : ArithmeticFunction ℕ
--|   The identity on `ℕ` as an `ArithmeticFunction`.

--| def ArithmeticFunction.pow (k : ℕ) : ArithmeticFunction ℕ
--|   `pow k n = n ^ k`, except `pow 0 0 = 0`.

--| def ArithmeticFunction.sigma (k : ℕ) : ArithmeticFunction ℕ
--|   `σ k n` is the sum of the `k`th powers of the divisors of `n`
declare_well_defined (k n : ℕ) : ArithmeticFunction.sigma k n if n ≠ 0

--| def ArithmeticFunction.cardFactors : ArithmeticFunction ℕ
--|   `Ω n` is the number of prime factors of `n`.
declare_well_defined (n : ℕ) : ArithmeticFunction.cardFactors n if n ≠ 0

--| def ArithmeticFunction.cardDistinctFactors : ArithmeticFunction ℕ
--|   `ω n` is the number of distinct prime factors of `n`.
-- Arithmetic functions are `0` at `0`.
declare_well_defined (n : ℕ) : ArithmeticFunction.cardDistinctFactors n if n ≠ 0

/-! ## Tags of operations not declared in this module -/
