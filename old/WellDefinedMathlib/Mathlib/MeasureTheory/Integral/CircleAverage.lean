import Mathlib.MeasureTheory.Integral.CircleAverage
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
import WellDefinedMathlib.Mathlib.Analysis.Normed.Algebra.Exponential
import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlib.Mathlib.Data.Sym.Sym2
import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlib.Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Integral.CircleAverage`

Mirror of `Mathlib.MeasureTheory.Integral.CircleAverage` (see `old/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.Integral.CircleAverage`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Real.circleAverage.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
--|    (f : ℂ → E) (c : ℂ) (R : ℝ) : E
--|   Define `circleAverage f c R` as the average value of `f` on the circle with center `c` and
--|   radius `R`. This is a real notion, which should not be confused with the complex path integral
--|   notion defined in `circleIntegral` (integrating with respect to `dz`).
-- `CompleteSpace E` is kept: the definition does not require it and the hit names it as the junk
-- case. `CircleIntegrable` is the integrability notion named in the module docstring.
declare_well_defined {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) (c : ℂ)
    (R : ℝ) :
    Real.circleAverage f c R if [CompleteSpace E, CircleIntegrable f c R]

/-! ## Tags of operations not declared in this module -/
