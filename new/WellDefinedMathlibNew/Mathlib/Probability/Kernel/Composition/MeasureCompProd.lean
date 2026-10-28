import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import WellDefinedMathlibNew.Mathlib.Probability.Kernel.Composition.CompProd

/-!
# Well-definedness tags for `Mathlib.Probability.Kernel.Composition.MeasureCompProd`

Mirror of `Mathlib.Probability.Kernel.Composition.MeasureCompProd` (see `new/scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Probability.Kernel.Composition.MeasureCompProd`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def MeasureTheory.Measure.compProd.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} (μ : MeasureTheory.Measure α)
--|    (κ : ProbabilityTheory.Kernel α β) : MeasureTheory.Measure (α × β)
--|   The composition-product of a measure and a kernel.
-- `0` if `μ` is not s-finite or `κ` is not s-finite (`compProd_of_not_sfinite`,
-- `compProd_of_not_isSFiniteKernel`), as `Kernel.compProd`. Not documented.
declare_well_defined trusted {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : MeasureTheory.Measure α) (κ : ProbabilityTheory.Kernel α β) :
  MeasureTheory.Measure.compProd μ κ if
    [MeasureTheory.SFinite μ, ProbabilityTheory.IsSFiniteKernel κ]

/-! ## Tags of operations not declared in this module -/
