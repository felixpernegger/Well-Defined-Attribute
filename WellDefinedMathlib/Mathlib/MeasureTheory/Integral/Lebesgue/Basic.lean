module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import all Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Function.SimpleFunc

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Integral.Lebesgue.Basic`

Mirror of `Mathlib.MeasureTheory.Integral.Lebesgue.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.Integral.Lebesgue.Basic`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.lintegral.{u_4} {α : Type u_4} {m : MeasurableSpace α}
--|    (μ : MeasureTheory.Measure α) (f : α → ENNReal) : ENNReal
--|   The **lower Lebesgue integral** of a function `f` with respect to a measure `μ`.
-- The supremum of integrals of simple functions below `f` in `ℝ≥0∞`: honest for every `f` (the
-- lower integral for non-measurable `f`); `0` on an empty space is the honest value.
-- total

/-! ## Tags of operations not declared in this module -/
