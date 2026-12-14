module

public import Mathlib.NumberTheory.LSeries.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant

/-!
# Well-definedness tags for `Mathlib.NumberTheory.LSeries.Basic`

The tags that can first be stated in `Mathlib.NumberTheory.LSeries.Basic` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def LSeries (f : ℕ → ℂ) (s : ℂ) : ℂ
--|   The value of the L-series of the sequence `f` at the point `s` if it converges absolutely
--|   there, and `0` otherwise.
-- Questionable: the docstring documents "the sum of the infinite series if it exists and zero
-- otherwise" (`LSeries.eq_zero_of_not_LSeriesSummable`), the `tsum` junk; it is not the analytic
-- continuation.
declare_well_defined (f : ℕ → ℂ) (s : ℂ) : LSeries f s if LSeriesSummable f s by
  · exact h_wd

/-! ## Tags of operations not declared in this module -/
