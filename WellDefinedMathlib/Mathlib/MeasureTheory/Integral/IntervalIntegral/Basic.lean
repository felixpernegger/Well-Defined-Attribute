module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Gauge
public import WellDefinedMathlib.Mathlib.LinearAlgebra.UnitaryGroup
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.Bochner.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`

The tags that can first be stated in `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def IntervalIntegrable.{u_3} {ε : Type u_3} [TopologicalSpace ε] [ENormedAddMonoid ε]
--|    (f : ℝ → ε) (μ : MeasureTheory.Measure ℝ) (a b : ℝ) : Prop
--|   A function `f` is called *interval integrable* with respect to a measure `μ` on an unordered
--|   interval `a..b` if it is integrable on both intervals `(a, b]` and `(b, a]`. One of these
--|   intervals is always empty, so this property is equivalent to `f` being integrable on `(min a
--|   b, max a b]`.
-- Only depends on `f` almost everywhere on `Ι a b`.
declare_well_defined {ε : Type*} [TopologicalSpace ε] [ENormedAddMonoid ε] (f : ℝ → ε)
    (μ : MeasureTheory.Measure ℝ) (a b : ℝ) :
  IntervalIntegrable f μ a b if
    ∀ᶠ x in MeasureTheory.ae (μ.restrict (Set.uIoc a b)), DefinedAt (f x) by
  -- The delegation holds where `f` is defined everywhere.
  · exact Filter.univ_mem
  · exact MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_uIoc h_wd
  · exact MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_uIoc' h_wd

--| def intervalIntegral.{u_5} {E : Type u_5} [NormedAddCommGroup E] [NormedSpace ℝ E]
--|    (f : ℝ → E) (a b : ℝ) (μ : MeasureTheory.Measure ℝ) : E
--|   The interval integral `∫ x in a..b, f x ∂μ` is defined as `∫ x in Ioc a b, f x ∂μ - ∫ x in Ioc
--|   b a, f x ∂μ`. If `a ≤ b`, then it equals `∫ x in Ioc a b, f x ∂μ`, otherwise it equals `-∫ x
--|   in Ioc b a, f x ∂μ`.
-- As the Bochner integral: `0` if `f` is not integrable or `E` is not complete.
declare_well_defined {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E)
    (a b : ℝ)
    (μ : MeasureTheory.Measure ℝ) :
  intervalIntegral f a b μ if
    [CompleteSpace E, ∀ᶠ x in MeasureTheory.ae (μ.restrict (Set.uIoc a b)), DefinedAt (f x),
     IntervalIntegrable f μ a b] by
  -- The delegation holds where `f` is defined everywhere.
  · exact Filter.univ_mem
  · exact MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_uIoc h_wd_2
  · exact h_wd_3.1
  · exact MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_uIoc' h_wd_2
  · exact h_wd_3.2

/-! ## Tags of operations not declared in this module -/
