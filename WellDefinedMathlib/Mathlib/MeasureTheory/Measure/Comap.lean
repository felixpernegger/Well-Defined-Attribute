module

public import Mathlib.MeasureTheory.Measure.Comap
import all Mathlib.MeasureTheory.Measure.Comap
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Map

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Measure.Comap`

Mirror of `Mathlib.MeasureTheory.Measure.Comap` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.MeasureTheory.Measure.Comap`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.Measure.comapₗ.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [MeasurableSpace β] (f : α → β) :
--|    MeasureTheory.Measure β →ₗ[ENNReal] MeasureTheory.Measure α
--|   Pullback of a `Measure` as a linear map. If `f` sends each measurable set to a measurable set,
--|   then for each measurable set `s` we have `comapₗ f μ s = μ (f '' s)`.
--|
--|   Note that if `f` is not injective, this definition assigns `Set.univ` measure zero.
--|
--|   If the linearity is not needed, please use `comap` instead, which works for a larger class of
--|   functions. `comapₗ` is an auxiliary definition and most lemmas deal with comap.
-- Questionable: as `comap` (non-injective `f` documented to give `0`), with
-- measurable instead of null measurable images.
declare_well_defined {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (f : α → β)
    (μ : MeasureTheory.Measure β) :
  MeasureTheory.Measure.comapₗ f μ if [Function.Injective f,
    ∀ s : Set α, MeasurableSet s → MeasurableSet (f '' s)]

--| def MeasureTheory.Measure.comap.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [MeasurableSpace β] (f : α → β) (μ : MeasureTheory.Measure β) :
--|    MeasureTheory.Measure α
--|   Pullback of a `Measure`. If `f` sends each measurable set to a null-measurable set, then for
--|   each measurable set `s` we have `comap f μ s = μ (f '' s)`.
--|
--|   Note that if `f` is not injective, this definition assigns `Set.univ` measure zero.
-- Questionable: the docstring documents that non-injective `f` give the zero
-- measure; the junk `0` for images that are not null measurable is undocumented (`comap_undef`).
declare_well_defined {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (f : α → β)
    (μ : MeasureTheory.Measure β) :
  MeasureTheory.Measure.comap f μ if [Function.Injective f,
    ∀ s : Set α, MeasurableSet s → MeasureTheory.NullMeasurableSet (f '' s) μ]

/-! ## Tags of operations not declared in this module -/
