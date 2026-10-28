import LiveLeanTriathlonSorry.Mathlib.Probability.Process.FiltrationNaturalLT
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import WellDefinedOldMathlib.Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import WellDefinedOldMathlib.Mathlib.MeasureTheory.VectorMeasure.Operations

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Probability.Process.FiltrationNaturalLT`

Mirror of `LiveLeanTriathlonSorry.Mathlib.Probability.Process.FiltrationNaturalLT` (see
`Archive/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`LiveLeanTriathlonSorry.Mathlib.Probability.Process.FiltrationNaturalLT`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Filtration.naturalLT.{u_1, u_2, u_3} {Ω : Type u_1} {β : Type u_2}
--|    [TopologicalSpace β] [TopologicalSpace.MetrizableSpace β] [mβ : MeasurableSpace β]
--|    [BorelSpace β] {ι : Type u_3} [Preorder ι] {m : MeasurableSpace Ω} (u : ι → Ω → β)
--|    (hum : ∀ (i : ι), MeasureTheory.StronglyMeasurable (u i)) :
--|    MeasureTheory.Filtration ι m
-- `⨆ j < i, comap (u j)`: the empty supremum (`i` minimal) is `⊥`, the trivial σ-algebra, as
-- intended.
declare_well_defined {Ω β : Type*} [TopologicalSpace β] [TopologicalSpace.MetrizableSpace β]
    [MeasurableSpace β] [BorelSpace β] {ι : Type*} [Preorder ι] {_m : MeasurableSpace Ω}
    (u : ι → Ω → β) (hum : ∀ i, MeasureTheory.StronglyMeasurable (u i)) :
  Filtration.naturalLT u hum for body
well_defined_iff {Ω β : Type*} [TopologicalSpace β] [TopologicalSpace.MetrizableSpace β]
    [MeasurableSpace β] [BorelSpace β] {ι : Type*} [Preorder ι] {_m : MeasurableSpace Ω}
    (u : ι → Ω → β) (hum : ∀ i, MeasureTheory.StronglyMeasurable (u i)) :
  Filtration.naturalLT u hum if []

/-! ## Tags of operations not declared in this module -/
