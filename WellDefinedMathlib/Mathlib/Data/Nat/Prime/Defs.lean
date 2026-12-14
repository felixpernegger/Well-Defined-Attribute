module

public import Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Prime.Defs`

The tags that can first be stated in `Mathlib.Data.Nat.Prime.Defs` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Nat.minFac (n : ℕ) : ℕ
--|   Returns the smallest prime factor of `n ≠ 1`.
declare_well_defined (n : ℕ) : Nat.minFac n if [n ≠ 1]

/-! ## Tags of operations not declared in this module -/
