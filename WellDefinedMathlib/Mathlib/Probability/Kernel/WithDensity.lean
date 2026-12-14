module

public import Mathlib.Probability.Kernel.WithDensity
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Gauge
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.Bochner.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Well-definedness tags for `Mathlib.Probability.Kernel.WithDensity`

The tags that can first be stated in `Mathlib.Probability.Kernel.WithDensity` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def ProbabilityTheory.Kernel.withDensity.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} (κ : ProbabilityTheory.Kernel α β)
--|    [ProbabilityTheory.IsSFiniteKernel κ] (f : α → β → ENNReal) :
--|    ProbabilityTheory.Kernel α β
--|   Kernel with image `(κ a).withDensity (f a)` if `Function.uncurry f` is measurable, and with
--|   image 0 otherwise. If `Function.uncurry f` is measurable, it satisfies `∫⁻ b, g b
--|   ∂(withDensity κ f hf a) = ∫⁻ b, f a b * g b ∂(κ a)`.
-- Questionable: the docstring documents "image 0 otherwise" for
-- non-measurable `Function.uncurry f` (`withDensity_of_not_measurable`), as `Kernel.map`.
declare_well_defined {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : ProbabilityTheory.Kernel α β) [ProbabilityTheory.IsSFiniteKernel κ]
    (f : α → β → ENNReal) :
  ProbabilityTheory.Kernel.withDensity κ f if Measurable (Function.uncurry f)

/-! ## Tags of operations not declared in this module -/
