module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import WellDefinedMathlib.Mathlib.Probability.Kernel.Composition.CompProd

/-!
# Well-definedness tags for `Mathlib.Probability.Kernel.Composition.MeasureCompProd`

The tags that can first be stated in `Mathlib.Probability.Kernel.Composition.MeasureCompProd` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.Measure.compProd.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} (μ : MeasureTheory.Measure α)
--|    (κ : ProbabilityTheory.Kernel α β) : MeasureTheory.Measure (α × β)
--|   The composition-product of a measure and a kernel.
-- `0` if `μ` is not s-finite or `κ` is not s-finite (`compProd_of_not_sfinite`,
-- `compProd_of_not_isSFiniteKernel`), as `Kernel.compProd`. Not documented.
declare_well_defined {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : MeasureTheory.Measure α) (κ : ProbabilityTheory.Kernel α β) :
  MeasureTheory.Measure.compProd μ κ if
    [MeasureTheory.SFinite μ, ProbabilityTheory.IsSFiniteKernel κ] by
  · have := h_wd_1
    infer_instance
  · have := h_wd_2
    infer_instance

/-! ## Tags of operations not declared in this module -/
