module

public import Mathlib.MeasureTheory.Measure.Sum
import all Mathlib.MeasureTheory.Measure.Sum
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Measure.Sum`

Mirror of `Mathlib.MeasureTheory.Measure.Sum` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.MeasureTheory.Measure.Sum`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.Measure.sum.{u_1, u_2} {α : Type u_1} {ι : Type u_2}
--|    {mα : MeasurableSpace α} (μ : ι → MeasureTheory.Measure α) : MeasureTheory.Measure α
--|   Sum of an indexed family of measures.
-- The sum of a family of measures; the empty sum `0` is honest.
-- total

/-! ## Tags of operations not declared in this module -/
