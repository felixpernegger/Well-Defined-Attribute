module

public import Mathlib.Data.Nat.PrimeFin
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Image
public import WellDefinedMathlib.Mathlib.Data.Nat.Factors

/-!
# Well-definedness tags for `Mathlib.Data.Nat.PrimeFin`

The tags that can first be stated in `Mathlib.Data.Nat.PrimeFin` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Nat.primeFactors (n : ℕ) : Finset ℕ
--|   The prime factors of a natural number as a finset.
-- `0` has no factorization (as for `primeFactorsList` and `factorization`).
declare_well_defined (n : ℕ) : n.primeFactors if n ≠ 0

/-! ## Tags of operations not declared in this module -/
