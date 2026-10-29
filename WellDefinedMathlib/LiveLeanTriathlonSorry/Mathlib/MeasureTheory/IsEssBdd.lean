module

public import LiveLeanTriathlonSorry.Mathlib.MeasureTheory.IsEssBdd
import all LiveLeanTriathlonSorry.Mathlib.MeasureTheory.IsEssBdd
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.MeasureTheory.IsEssBdd`

Mirror of `LiveLeanTriathlonSorry.Mathlib.MeasureTheory.IsEssBdd` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`LiveLeanTriathlonSorry.Mathlib.MeasureTheory.IsEssBdd`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev IsEssBdd.{u_1, u_2} {α : Type u_1} {β : Type u_2} [MeasurableSpace α]
--|    [ConditionallyCompleteLattice β] (f : α → β)
--|    (μ : MeasureTheory.Measure α := by volume_tac) : Prop
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined {α β : Type*} [MeasurableSpace α] [ConditionallyCompleteLattice β]
    (f : α → β) (μ : MeasureTheory.Measure α) : IsEssBdd f μ if []

--| def superlevel_set.{u_1, u_2} {α : Type u_1} {β : Type u_2} [LT β] (f : α → β) (c : β) :
--|    Set α
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined {α β : Type*} [LT β] (f : α → β) (c : β) : superlevel_set f c if []

/-! ## Tags of operations not declared in this module -/
