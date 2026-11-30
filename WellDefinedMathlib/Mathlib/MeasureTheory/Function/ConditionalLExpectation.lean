module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import all Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Function.ConditionalLExpectation`

Mirror of `Mathlib.MeasureTheory.Function.ConditionalLExpectation` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.Function.ConditionalLExpectation`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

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
      ∃ hm : mΩ ≤ mΩ₀, MeasureTheory.SigmaFinite (P.trim hm) by
  -- As `setLIntegral_condLExp`.
  rename_i hm _ _
  have h := (MeasureTheory.withDensity_absolutelyContinuous P X).trim hm
  have : MeasureTheory.SFinite ((P.withDensity X).trim hm) :=
    MeasureTheory.sfinite_of_absolutelyContinuous h
  infer_instance

/-! ## Tags of operations not declared in this module -/
