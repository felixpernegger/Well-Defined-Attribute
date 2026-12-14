module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.LogDeriv
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Algebra.Exponential
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Log.Basic
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Arcosh`

The tags that can first be stated in `Mathlib.Analysis.SpecialFunctions.Arcosh` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Real.arcosh (x : ℝ) : ℝ
--|   `arcosh` is defined using a logarithm, `arcosh x = log (x + √(x ^ 2 - 1))`.
declare_well_defined (x : ℝ) : Real.arcosh x if 1 ≤ x by
  · nlinarith
  · have : 0 ≤ x ^ 2 - 1 := by nlinarith
    positivity

/-! ## Tags of operations not declared in this module -/
