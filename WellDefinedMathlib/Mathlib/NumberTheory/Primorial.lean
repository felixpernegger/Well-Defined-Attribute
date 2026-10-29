module

public import Mathlib.NumberTheory.Primorial
import all Mathlib.NumberTheory.Primorial
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import WellDefinedMathlib.Mathlib.NumberTheory.PrimeCounting
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Well-definedness tags for `Mathlib.NumberTheory.Primorial`

Mirror of `Mathlib.NumberTheory.Primorial` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.NumberTheory.Primorial`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def primorial (n : ℕ) : ℕ
--|   The primorial `n#` of `n` is the product of the primes less than or equal to `n`.
-- total

/-! ## Tags of operations not declared in this module -/
