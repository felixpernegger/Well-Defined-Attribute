module

public import Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic
public import WellDefinedMathlib.Mathlib.Data.Set.Operations

/-!
# Well-definedness tags for `Mathlib.Data.NNRat.Defs`

The tags that can first be stated in `Mathlib.Data.NNRat.Defs` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Rat.toNNRat (q : ℚ) : ℚ≥0
--|   Reinterpret a rational number `q` as a non-negative rational number. Returns `0` if `q ≤ 0`.
-- Questionable: `toNNRat q = 0` for `q ≤ 0` is documented: a clamp, as
-- `Real.toNNReal`.
declare_well_defined (q : ℚ) : Rat.toNNRat q if 0 ≤ q

--| def NNRat.divNat (n d : ℕ) : ℚ≥0
--|   Form the quotient `n / d` where `n d : ℕ`.
--|
--|   See also `Rat.divInt` and `mkRat`.
-- `divNat n 0 = 0` (via `Rat.divInt n 0 = 0`): division by zero. Not documented.
declare_well_defined (n d : ℕ) : NNRat.divNat n d if d ≠ 0

/-! ## Tags of operations not declared in this module -/

-- Questionable: truncated subtraction (`a - b = 0` for `a < b`), as for `ℕ` and `ℝ≥0`.
declare_well_defined (a b : NNRat) : a - b if b ≤ a
