import Mathlib.MeasureTheory.Integral.SetToL1.Function
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Analysis.Normed.Operator.Mul
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Determinant
import WellDefinedOldMathlib.Mathlib.MeasureTheory.Function.LpSpace.Basic
import WellDefinedOldMathlib.Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Integral.SetToL1.Function`

Mirror of `Mathlib.MeasureTheory.Integral.SetToL1.Function` (see `Archive/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.Integral.SetToL1.Function`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def MeasureTheory.setToFun.{u_1, u_2, u_3} {α : Type u_1} {E : Type u_2} {F : Type u_3}
--|    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
--|    {m : MeasurableSpace α} (μ : MeasureTheory.Measure α) (T : Set α → E →L[ℝ] F)
--|    {C : ℝ} (hT : MeasureTheory.DominatedFinMeasAdditive μ T C) (f : α → E) : F
--|   Extend `T : Set α → E →L[ℝ] F` to `(α → E) → F` (for integrable functions `α → E`). We set it
--|   to 0 if the function is not integrable or if the target space is not complete.
-- As the Bochner integral: documented `0` for non-integrable `f` and incomplete `F`
-- (`setToFun_undef`).
declare_well_defined {α E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : MeasurableSpace α}
    (μ : MeasureTheory.Measure α) (T : Set α → E →L[ℝ] F) {C : ℝ}
    (hT : MeasureTheory.DominatedFinMeasAdditive μ T C) (f : α → E) :
  MeasureTheory.setToFun μ T hT f if [CompleteSpace F, MeasureTheory.Integrable f μ]

/-! ## Tags of operations not declared in this module -/
