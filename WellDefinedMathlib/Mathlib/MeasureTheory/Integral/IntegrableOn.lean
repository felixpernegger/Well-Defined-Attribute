module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Integral.IntegrableOn`

Mirror of `Mathlib.MeasureTheory.Integral.IntegrableOn` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.MeasureTheory.Integral.IntegrableOn`)
are generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def StronglyMeasurableAtFilter.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    {mα : MeasurableSpace α} [TopologicalSpace β] (f : α → β) (l : Filter α)
--|    (μ : MeasureTheory.Measure α := by volume_tac) : Prop
--|   A function `f` is strongly measurable at a filter `l` w.r.t. a measure `μ` if it is ae
--|   strongly measurable w.r.t. `μ.restrict s` for some `s ∈ l`.

--| def MeasureTheory.IntegrableOn.{u_1, u_3} {α : Type u_1} {ε : Type u_3}
--|    {mα : MeasurableSpace α} [TopologicalSpace ε] [ContinuousENorm ε] (f : α → ε)
--|    (s : Set α) (μ : MeasureTheory.Measure α := by volume_tac) : Prop
--|   A function is `IntegrableOn` a set `s` if it is almost everywhere strongly measurable on `s`
--|   and if the integral of its pointwise norm over `s` is less than infinity.
-- Integrability on `s` only depends on `f` almost everywhere on `s`.
declare_well_defined {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε]
    [ContinuousENorm ε] (f : α → ε) (s : Set α) (μ : MeasureTheory.Measure α) :
  MeasureTheory.IntegrableOn f s μ if ∀ᶠ x in MeasureTheory.ae (μ.restrict s), DefinedAt (f x) by
  -- The delegation holds where `f` is defined everywhere.
  · exact Filter.univ_mem

--| def MeasureTheory.IntegrableAtFilter.{u_1, u_3} {α : Type u_1} {ε : Type u_3}
--|    {mα : MeasurableSpace α} [TopologicalSpace ε] [ContinuousENorm ε] (f : α → ε)
--|    (l : Filter α) (μ : MeasureTheory.Measure α := by volume_tac) : Prop
--|   We say that a function `f` is *integrable at filter* `l` if it is integrable on some set `s ∈
--|   l`. Equivalently, it is eventually integrable on `s` in `l.smallSets`.

/-! ## Tags of operations not declared in this module -/
