module

public import Mathlib.Probability.Kernel.Composition.Prod
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Probability.Kernel.Composition.ParallelComp

/-!
# Well-definedness tags for `Mathlib.Probability.Kernel.Composition.Prod`

The tags that can first be stated in `Mathlib.Probability.Kernel.Composition.Prod` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def ProbabilityTheory.Kernel.prod.{u_1, u_2, u_4} {α : Type u_1} {β : Type u_2}
--|    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {γ : Type u_4}
--|    {mγ : MeasurableSpace γ} (κ : ProbabilityTheory.Kernel α β)
--|    (η : ProbabilityTheory.Kernel α γ) : ProbabilityTheory.Kernel α (β × γ)
--|   Product of two kernels. This is meaningful only when the kernels are s-finite.
-- "Meaningful only when the kernels are s-finite" (docstring); `0` otherwise
-- (`prod_of_not_isSFiniteKernel_left`, `prod_of_not_isSFiniteKernel_right`).
declare_well_defined {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : ProbabilityTheory.Kernel α β) (η : ProbabilityTheory.Kernel α γ) :
  ProbabilityTheory.Kernel.prod κ η if
    [ProbabilityTheory.IsSFiniteKernel κ, ProbabilityTheory.IsSFiniteKernel η]

/-! ## Tags of operations not declared in this module -/
