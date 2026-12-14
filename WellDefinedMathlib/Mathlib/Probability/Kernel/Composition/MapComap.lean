module

public import Mathlib.Probability.Kernel.Composition.MapComap
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Function.SimpleFunc
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.HausdorffDistance
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Probability.Kernel.Composition.MapComap`

The tags that can first be stated in `Mathlib.Probability.Kernel.Composition.MapComap` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def ProbabilityTheory.Kernel.map.{u_1, u_2, u_4} {α : Type u_1} {β : Type u_2}
--|    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {γ : Type u_4} [MeasurableSpace γ]
--|    (κ : ProbabilityTheory.Kernel α β) (f : β → γ) : ProbabilityTheory.Kernel α γ
--|   The pushforward of a kernel along a function. If the function is not measurable, we use zero
--|   instead. This choice of junk value ensures that typeclass inference can infer that the `map`
--|   of a kernel satisfying `IsZeroOrMarkovKernel` again satisfies this property.
declare_well_defined {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : ProbabilityTheory.Kernel α β) (f : β → γ) :
    ProbabilityTheory.Kernel.map κ f if Measurable f

/-! ## Tags of operations not declared in this module -/
