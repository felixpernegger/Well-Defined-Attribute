module

public import Mathlib.Probability.Kernel.Composition.MapComap
import all Mathlib.Probability.Kernel.Composition.MapComap
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Count
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.HausdorffDistance
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Probability.Kernel.Composition.MapComap`

Mirror of `Mathlib.Probability.Kernel.Composition.MapComap` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Probability.Kernel.Composition.MapComap`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def ProbabilityTheory.Kernel.mapOfMeasurable.{u_1, u_2, u_4} {α : Type u_1} {β : Type u_2}
--|    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {γ : Type u_4}
--|    {mγ : MeasurableSpace γ} (κ : ProbabilityTheory.Kernel α β) (f : β → γ)
--|    (hf : Measurable f) : ProbabilityTheory.Kernel α γ
--|   The pushforward of a kernel along a measurable function. This is an implementation detail, use
--|   `map κ f` instead.
-- skip: implementation detail of `Kernel.map` (as documented)

--| def ProbabilityTheory.Kernel.map.{u_1, u_2, u_4} {α : Type u_1} {β : Type u_2}
--|    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {γ : Type u_4} [MeasurableSpace γ]
--|    (κ : ProbabilityTheory.Kernel α β) (f : β → γ) : ProbabilityTheory.Kernel α γ
--|   The pushforward of a kernel along a function. If the function is not measurable, we use zero
--|   instead. This choice of junk value ensures that typeclass inference can infer that the `map`
--|   of a kernel satisfying `IsZeroOrMarkovKernel` again satisfies this property.
declare_well_defined {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : ProbabilityTheory.Kernel α β) (f : β → γ) :
    ProbabilityTheory.Kernel.map κ f if Measurable f

--| def ProbabilityTheory.Kernel.comap.{u_1, u_2, u_4} {α : Type u_1} {β : Type u_2}
--|    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {γ : Type u_4}
--|    {mγ : MeasurableSpace γ} (κ : ProbabilityTheory.Kernel α β) (g : γ → α)
--|    (hg : Measurable g) : ProbabilityTheory.Kernel γ β
--|   Pullback of a kernel, such that for each set s `comap κ g hg c s = κ (g c) s`. We include
--|   measurability in the assumptions instead of using junk values to make sure that typeclass
--|   inference can infer that the `comap` of a Markov kernel is again a Markov kernel.
-- total

--| def ProbabilityTheory.Kernel.prodMkLeft.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2}
--|    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} (γ : Type u_5) [MeasurableSpace γ]
--|    (κ : ProbabilityTheory.Kernel α β) : ProbabilityTheory.Kernel (γ × α) β
--|   Define a `Kernel (γ × α) β` from a `Kernel α β` by taking the comap of the projection.
-- total

--| def ProbabilityTheory.Kernel.prodMkRight.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2}
--|    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} (γ : Type u_5) [MeasurableSpace γ]
--|    (κ : ProbabilityTheory.Kernel α β) : ProbabilityTheory.Kernel (α × γ) β
--|   Define a `Kernel (α × γ) β` from a `Kernel α β` by taking the comap of the projection.
-- total

--| def ProbabilityTheory.Kernel.swapLeft.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {γ : Type u_3} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
--|    {mγ : MeasurableSpace γ} (κ : ProbabilityTheory.Kernel (α × β) γ) :
--|    ProbabilityTheory.Kernel (β × α) γ
--|   Define a `Kernel (β × α) γ` from a `Kernel (α × β) γ` by taking the comap of `Prod.swap`.
-- total

--| def ProbabilityTheory.Kernel.swapRight.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {γ : Type u_3} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
--|    {mγ : MeasurableSpace γ} (κ : ProbabilityTheory.Kernel α (β × γ)) :
--|    ProbabilityTheory.Kernel α (γ × β)
--|   Define a `Kernel α (γ × β)` from a `Kernel α (β × γ)` by taking the map of `Prod.swap`. We use
--|   `mapOfMeasurable` in the definition for better defeqs.
-- total

--| def ProbabilityTheory.Kernel.fst.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {γ : Type u_3} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
--|    {mγ : MeasurableSpace γ} (κ : ProbabilityTheory.Kernel α (β × γ)) :
--|    ProbabilityTheory.Kernel α β
--|   Define a `Kernel α β` from a `Kernel α (β × γ)` by taking the map of the first projection. We
--|   use `mapOfMeasurable` for better defeqs.
-- total

--| def ProbabilityTheory.Kernel.snd.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {γ : Type u_3} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
--|    {mγ : MeasurableSpace γ} (κ : ProbabilityTheory.Kernel α (β × γ)) :
--|    ProbabilityTheory.Kernel α γ
--|   Define a `Kernel α γ` from a `Kernel α (β × γ)` by taking the map of the second projection. We
--|   use `mapOfMeasurable` for better defeqs.
-- total

--| def ProbabilityTheory.Kernel.sectL.{u_1, u_2, u_4} {α : Type u_1} {β : Type u_2}
--|    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {γ : Type u_4}
--|    {mγ : MeasurableSpace γ} (κ : ProbabilityTheory.Kernel (α × β) γ) (b : β) :
--|    ProbabilityTheory.Kernel α γ
--|   Define a `Kernel α γ` from a `Kernel (α × β) γ` by taking the comap of `fun a ↦ (a, b)` for a
--|   given `b : β`.
-- total

--| def ProbabilityTheory.Kernel.sectR.{u_1, u_2, u_4} {α : Type u_1} {β : Type u_2}
--|    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {γ : Type u_4}
--|    {mγ : MeasurableSpace γ} (κ : ProbabilityTheory.Kernel (α × β) γ) (a : α) :
--|    ProbabilityTheory.Kernel β γ
--|   Define a `Kernel β γ` from a `Kernel (α × β) γ` by taking the comap of `fun b ↦ (a, b)` for a
--|   given `a : α`.
-- total

/-! ## Tags of operations not declared in this module -/
