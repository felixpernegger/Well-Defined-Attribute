module

public import Mathlib.MeasureTheory.Measure.Map
import all Mathlib.MeasureTheory.Measure.Map
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Measure.Map`

Mirror of `Mathlib.MeasureTheory.Measure.Map` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.MeasureTheory.Measure.Map`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.Measure.liftLinear.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    {mα : MeasurableSpace α} [MeasurableSpace β]
--|    (f : MeasureTheory.OuterMeasure α →ₗ[ENNReal] MeasureTheory.OuterMeasure β)
--|    (hf : ∀ (μ : MeasureTheory.Measure α), inst✝ ≤ (f μ.toOuterMeasure).caratheodory) :
--|    MeasureTheory.Measure α →ₗ[ENNReal] MeasureTheory.Measure β
--|   Lift a linear map between `OuterMeasure` spaces such that for each measure `μ` every
--|   measurable set is Carathéodory-measurable w.r.t. `f μ` to a linear map between `Measure`
--|   spaces.
-- The Carathéodory condition is a hypothesis.
-- total

--| def MeasureTheory.Measure.mapₗ.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [MeasurableSpace β] (f : α → β) :
--|    MeasureTheory.Measure α →ₗ[ENNReal] MeasureTheory.Measure β
--|   The pushforward of a measure as a linear map. It is defined to be `0` if `f` is not a
--|   measurable function.
-- "It is defined to be `0` if `f` is not a measurable function" (as `VectorMeasure.mapₗ`).
declare_well_defined {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (f : α → β)
    (μ : MeasureTheory.Measure α) :
  MeasureTheory.Measure.mapₗ f μ if Measurable f

--| def MeasureTheory.Measure.map.{u_4, u_5} {α : Type u_4} {β : Type u_5} [MeasurableSpace α]
--|    [MeasurableSpace β] (f : α → β) (μ : MeasureTheory.Measure α) :
--|    MeasureTheory.Measure β
--|   The pushforward of a measure. If `f` is not an almost everywhere measurable function, we
--|   define it to be `0` if `μ = 0`, and to be an arbitrary Dirac mass otherwise. That way we
--|   always have `map f 0 = 0`, and the push-forward of a probability measure is always a
--|   probability measure.
-- "If `f` is not an almost everywhere measurable function, we define it to be `0` if `μ = 0`,
-- and to be an arbitrary Dirac mass otherwise" (`map_of_not_aemeasurable_of_ne_zero`).
declare_well_defined {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (f : α → β)
    (μ : MeasureTheory.Measure α) :
  MeasureTheory.Measure.map f μ if AEMeasurable f μ by
  exact h_wd.measurable_mk

/-! ## Tags of operations not declared in this module -/
