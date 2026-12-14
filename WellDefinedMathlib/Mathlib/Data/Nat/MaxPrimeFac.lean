module

public import Mathlib.Data.Nat.MaxPrimeFac
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Nat.PrimeFin
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Nat.MaxPrimeFac`

The tags that can first be stated in `Mathlib.Data.Nat.MaxPrimeFac` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Nat.maxPrimeFac (n : ℕ) : ℕ
--|   The greatest prime divisor of a natural number `n > 1`.
--|
--|   At the exceptional inputs `n = 0` and `n = 1`, it returns the explicit default `n` because
--|   `n.primeFactorsList` is empty.
declare_well_defined (n : ℕ) : Nat.maxPrimeFac n if 1 < n

/-! ## Tags of operations not declared in this module -/
