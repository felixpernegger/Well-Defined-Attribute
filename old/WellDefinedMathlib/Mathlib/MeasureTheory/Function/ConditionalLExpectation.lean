import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
import WellDefinedMathlib.Mathlib.Analysis.InnerProductSpace.PiL2
import WellDefinedMathlib.Mathlib.Analysis.Normed.Algebra.Exponential
import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.Bochner.Basic
import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedMathlib.Mathlib.RingTheory.Polynomial.Bernstein

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Function.ConditionalLExpectation`

Mirror of `Mathlib.MeasureTheory.Function.ConditionalLExpectation` (see `old/scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.Function.ConditionalLExpectation`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def MeasureTheory.condLExp.{u_2} {Ω : Type u_2} {mΩ₀ : MeasurableSpace Ω}
--|    (mΩ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω) (X : Ω → ENNReal) :
--|    Ω → ENNReal
--|   Conditional (Lebesgue) expectation of a function, with notation `P⁻[X|mΩ]`.
--|
--|   It is defined as `0` if either `¬ mΩ ≤ mΩ₀` or `hm : mΩ ≤ mΩ₀` but `¬ SigmaFinite (P.trim
--|   hm)`.
--|
--|   One should typically not use the definition directly.
-- The second condition depends on the proof of the first, hence the `∃`. The honest value is
-- only determined up to `P`-a.e. equality (see `ae_eq_condLExp`).
declare_well_defined {Ω : Type*} {mΩ₀ : MeasurableSpace Ω} (mΩ : MeasurableSpace Ω)
    (P : @MeasureTheory.Measure Ω mΩ₀) (X : Ω → ENNReal) :
    MeasureTheory.condLExp mΩ P X if
      ∃ hm : mΩ ≤ mΩ₀, MeasureTheory.SigmaFinite (P.trim hm)

/-! ## Tags of operations not declared in this module -/
