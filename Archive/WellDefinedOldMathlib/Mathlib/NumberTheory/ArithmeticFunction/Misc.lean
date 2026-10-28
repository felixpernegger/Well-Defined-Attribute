import Mathlib.NumberTheory.ArithmeticFunction.Misc
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedOldMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedOldMathlib.Mathlib.Data.Nat.Bits
import WellDefinedOldMathlib.Mathlib.Data.Nat.Factorization.Defs
import WellDefinedOldMathlib.Mathlib.NumberTheory.Divisors
import WellDefinedOldMathlib.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedOldMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Well-definedness tags for `Mathlib.NumberTheory.ArithmeticFunction.Misc`

Mirror of `Mathlib.NumberTheory.ArithmeticFunction.Misc` (see `Archive/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.NumberTheory.ArithmeticFunction.Misc`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| def ArithmeticFunction.prodPrimeFactors.{u_1} {R : Type u_1} [CommMonoidWithZero R]
--|    (f : ℕ → R) : ArithmeticFunction R
--|   The map $n \mapsto \prod_{p \mid n} f(p)$ as an arithmetic function
-- Arithmetic functions are `0` at `0`, where every prime divides.
declare_well_defined {R : Type*} [CommMonoidWithZero R] (f : ℕ → R) (n : ℕ) :
  ArithmeticFunction.prodPrimeFactors f n if n ≠ 0

--| def ArithmeticFunction.id : ArithmeticFunction ℕ
--|   The identity on `ℕ` as an `ArithmeticFunction`.
-- `id 0 = 0` is the identity.
-- total

--| def ArithmeticFunction.pow (k : ℕ) : ArithmeticFunction ℕ
--|   `pow k n = n ^ k`, except `pow 0 0 = 0`.
-- Questionable: `pow 0 0 = 0` is documented (arithmetic functions are `0` at
-- `0`), but `0 ^ 0 = 1`.
declare_well_defined (k n : ℕ) : ArithmeticFunction.pow k n if k ≠ 0 ∨ n ≠ 0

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
