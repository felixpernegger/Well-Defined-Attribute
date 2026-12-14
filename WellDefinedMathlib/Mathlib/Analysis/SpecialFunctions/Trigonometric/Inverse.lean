module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Complex.Trigonometric
public import WellDefinedMathlib.Mathlib.Analysis.SpecificLimits.Normed
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse`

The tags that can first be stated in `Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Real.arcsin : ℝ → ℝ
--|   Inverse of the `sin` function, returns values in the range `-π / 2 ≤ arcsin x ≤ π / 2`. It
--|   defaults to `-π / 2` on `(-∞, -1)` and to `π / 2` to `(1, ∞)`.
declare_well_defined (x : ℝ) : Real.arcsin x if [-1 ≤ x, x ≤ 1]

--| def Real.arccos (x : ℝ) : ℝ
--|   Inverse of the `cos` function, returns values in the range `0 ≤ arccos x` and `arccos x ≤ π`.
--|   It defaults to `π` on `(-∞, -1)` and to `0` to `(1, ∞)`.
declare_well_defined (x : ℝ) : Real.arccos x if [-1 ≤ x, x ≤ 1]

/-! ## Tags of operations not declared in this module -/
