module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import all Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse`

Mirror of `Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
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

--| def Real.sinPartialHomeomorph : OpenPartialHomeomorph ℝ ℝ
--|   `Real.sin` as an `OpenPartialHomeomorph` between `(-π / 2, π / 2)` and `(-1, 1)`.
-- total

--| def Real.sinPartialEquiv : PartialEquiv ℝ ℝ
--|   `Real.sin` and `Real.arcsin` as a (partial) equivalence from `[-(π / 2), (π / 2)]` to `[-1,
--|   1]`
-- total

--| def Real.cosPartialHomeomorph : OpenPartialHomeomorph ℝ ℝ
--|   `Real.cos` as an `OpenPartialHomeomorph` between `(0, π)` and `(-1, 1)`.
-- total

--| def Real.cosPartialEquiv : PartialEquiv ℝ ℝ
--|   `Real.cos` and `Real.arccos` as a (partial) equivalence from `[0, π]` to `[-1, 1]`
-- total

/-! ## Tags of operations not declared in this module -/
