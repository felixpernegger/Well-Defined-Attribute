module

public import Mathlib.Probability.Kernel.Composition.ParallelComp
import all Mathlib.Probability.Kernel.Composition.ParallelComp
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Prod
public import WellDefinedMathlib.Mathlib.Probability.Kernel.Composition.MapComap

/-!
# Well-definedness tags for `Mathlib.Probability.Kernel.Composition.ParallelComp`

The tags that can first be stated in `Mathlib.Probability.Kernel.Composition.ParallelComp` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def ProbabilityTheory.Kernel.parallelComp.{u_5, u_6, u_7, u_8} {α : Type u_5}
--|    {β : Type u_6} {γ : Type u_7} {δ : Type u_8} {mα : MeasurableSpace α}
--|    {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ} {mδ : MeasurableSpace δ}
--|    (κ : ProbabilityTheory.Kernel α β) (η : ProbabilityTheory.Kernel γ δ) :
--|    ProbabilityTheory.Kernel (α × γ) (β × δ)
--|   Parallel product of two kernels.
-- `0` unless both kernels are s-finite (`parallelComp_of_not_isSFiniteKernel_left/right`),
-- undocumented; as `Kernel.compProd`.
declare_well_defined {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] (κ : ProbabilityTheory.Kernel α β) (η : ProbabilityTheory.Kernel γ δ) :
  ProbabilityTheory.Kernel.parallelComp κ η if
    [ProbabilityTheory.IsSFiniteKernel κ, ProbabilityTheory.IsSFiniteKernel η] by
  infer_instance

/-! ## Tags of operations not declared in this module -/
