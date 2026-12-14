module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.LogDeriv
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Algebra.Exponential
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Well-definedness tags for `Mathlib.NumberTheory.Harmonic.EulerMascheroni`

The tags that can first be stated in `Mathlib.NumberTheory.Harmonic.EulerMascheroni` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Real.eulerMascheroniSeq' (n : ℕ) : ℝ
--|   The sequence with `n`-th term `harmonic n - log n`. We use a junk value for `n = 0`, in order
--|   to have the sequence be strictly decreasing.
declare_well_defined (n : ℕ) : Real.eulerMascheroniSeq' n if n ≠ 0 by
  · exact_mod_cast Nat.pos_of_ne_zero h_wd

/-! ## Tags of operations not declared in this module -/
