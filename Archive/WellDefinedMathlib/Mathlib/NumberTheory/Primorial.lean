import Mathlib.NumberTheory.Primorial
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedMathlib.Mathlib.NumberTheory.PrimeCounting
import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Well-definedness tags for `Mathlib.NumberTheory.Primorial`

Mirror of `Mathlib.NumberTheory.Primorial` (see `Archive/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.NumberTheory.Primorial`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def primorial (n : ℕ) : ℕ
--|   The primorial `n#` of `n` is the product of the primes less than or equal to `n`.
-- total

/-! ## Tags of operations not declared in this module -/
