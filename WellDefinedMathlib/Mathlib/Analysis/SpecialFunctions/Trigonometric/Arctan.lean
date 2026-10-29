module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import all Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan`

Mirror of `Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Real.tanOrderIso : ↑(Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ≃o ℝ
--|   `Real.tan` as an `OrderIso` between `(-(π / 2), π / 2)` and `ℝ`.
-- total

--| def Real.arctan (x : ℝ) : ℝ
--|   Inverse of the `tan` function, returns values in the range `-π / 2 < arctan x` and `arctan x <
--|   π / 2`
-- total

--| def Real.tanPartialHomeomorph : OpenPartialHomeomorph ℝ ℝ
--|   `Real.tan` as an `OpenPartialHomeomorph` between `(-(π / 2), π / 2)` and the whole line.
-- total

/-! ## Tags of operations not declared in this module -/
