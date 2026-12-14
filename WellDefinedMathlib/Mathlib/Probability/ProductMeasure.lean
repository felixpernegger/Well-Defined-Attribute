module

public import Mathlib.Probability.ProductMeasure
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.LinearAlgebra.AffineSpace.Dimension
public import WellDefinedMathlib.Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.VectorMeasure.Operations
public import WellDefinedMathlib.Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import WellDefinedMathlib.Mathlib.Probability.Kernel.Composition.Prod

/-!
# Well-definedness tags for `Mathlib.Probability.ProductMeasure`

The tags that can first be stated in `Mathlib.Probability.ProductMeasure` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.Measure.infinitePi.{u_1, u_2} {ι : Type u_1} {X : ι → Type u_2}
--|    {mX : (i : ι) → MeasurableSpace (X i)} (μ : (i : ι) → MeasureTheory.Measure (X i)) :
--|    MeasureTheory.Measure ((i : ι) → X i)
--|   The product measure of an arbitrary family of probability measures. It is defined as the
--|   unique extension of the function which gives to cylinders the measure given by the associated
--|   product measure.
--|
--|   It is defined via an `if ... then ... else` so that it can be manipulated without carrying a
--|   proof that the measures are probability measures.
-- `if h : ∀ i, IsProbabilityMeasure (μ i) then … else 0`: the docstring explains the `if`
-- (no instance argument), but the fallback `0` is not a product measure of the family.
declare_well_defined {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : (i : ι) → MeasureTheory.Measure (X i)) :
  MeasureTheory.Measure.infinitePi μ if ∀ i, MeasureTheory.IsProbabilityMeasure (μ i)

/-! ## Tags of operations not declared in this module -/
