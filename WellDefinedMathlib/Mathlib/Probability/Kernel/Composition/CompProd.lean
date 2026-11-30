module

public import Mathlib.Probability.Kernel.Composition.CompProd
import all Mathlib.Probability.Kernel.Composition.CompProd
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Probability.Kernel.Composition.ParallelComp

/-!
# Well-definedness tags for `Mathlib.Probability.Kernel.Composition.CompProd`

Mirror of `Mathlib.Probability.Kernel.Composition.CompProd` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Probability.Kernel.Composition.CompProd`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def ProbabilityTheory.Kernel.compProd.{u_4, u_5, u_6} {α : Type u_4} {β : Type u_5}
--|    {γ : Type u_6} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
--|    {mγ : MeasurableSpace γ} (κ : ProbabilityTheory.Kernel α β)
--|    (η : ProbabilityTheory.Kernel (α × β) γ) : ProbabilityTheory.Kernel α (β × γ)
--|   Composition-Product of kernels. For s-finite kernels, it satisfies `∫⁻ bc, f bc ∂(compProd κ η
--|   a) = ∫⁻ b, ∫⁻ c, f (b, c) ∂(η (a, b)) ∂(κ a)` (see
--|   `ProbabilityTheory.Kernel.lintegral_compProd`). If either of the kernels is not s-finite,
--|   `compProd` is given the junk value 0.
declare_well_defined {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : ProbabilityTheory.Kernel α β)
    (η : ProbabilityTheory.Kernel (α × β) γ) :
    ProbabilityTheory.Kernel.compProd κ η if
      [ProbabilityTheory.IsSFiniteKernel κ, ProbabilityTheory.IsSFiniteKernel η] by
  all_goals infer_instance

/-! ## Tags of operations not declared in this module -/
