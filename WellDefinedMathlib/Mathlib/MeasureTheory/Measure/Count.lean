module

public import Mathlib.MeasureTheory.Measure.Count
import all Mathlib.MeasureTheory.Measure.Count
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Restrict

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Measure.Count`

Mirror of `Mathlib.MeasureTheory.Measure.Count` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.MeasureTheory.Measure.Count`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.Measure.count.{u_1} {α : Type u_1} [MeasurableSpace α] :
--|    MeasureTheory.Measure α
--|   Counting measure on any measurable space.
-- `∞` for infinite sets is the honest count.
-- total

/-! ## Tags of operations not declared in this module -/
