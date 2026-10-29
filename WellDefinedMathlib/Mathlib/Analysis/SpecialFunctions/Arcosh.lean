module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
import all Mathlib.Analysis.SpecialFunctions.Arcosh
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.LogDeriv
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Algebra.Exponential
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Log.Basic
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Arcosh`

Mirror of `Mathlib.Analysis.SpecialFunctions.Arcosh` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Analysis.SpecialFunctions.Arcosh`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Real.arcosh (x : ℝ) : ℝ
--|   `arcosh` is defined using a logarithm, `arcosh x = log (x + √(x ^ 2 - 1))`.
declare_well_defined (x : ℝ) : Real.arcosh x if 1 ≤ x by
  · nlinarith
  · have : 0 ≤ x ^ 2 - 1 := by nlinarith
    positivity

--| def Real.coshPartialEquiv : PartialEquiv ℝ ℝ
--|   `Real.cosh` as a `PartialEquiv` from $[0, ∞)$ to $[1, ∞)$.
-- total

--| def Real.coshOpenPartialHomeomorph : OpenPartialHomeomorph ℝ ℝ
--|   `Real.cosh` as an `OpenPartialHomeomorph` from $(0, ∞)$ to $(1, ∞)$.
-- total

/-! ## Tags of operations not declared in this module -/
