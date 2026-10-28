import Mathlib.NumberTheory.Primorial
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedOldMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedOldMathlib.Mathlib.NumberTheory.PrimeCounting
import WellDefinedOldMathlib.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedOldMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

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
