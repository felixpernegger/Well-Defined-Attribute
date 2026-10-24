import Mathlib.MeasureTheory.Integral.Bochner.Basic
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Eval
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlib.Mathlib.Analysis.Normed.Operator.Mul
import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlib.Mathlib.GroupTheory.Exponent
import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Ideal
import WellDefinedMathlib.Mathlib.MeasureTheory.Function.LpSpace.Basic
import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Integral.Bochner.Basic`

Mirror of `Mathlib.MeasureTheory.Integral.Bochner.Basic` (see `old/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.Integral.Bochner.Basic`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| def MeasureTheory.integral.{u_6, u_7} {α : Type u_6} {G : Type u_7} [NormedAddCommGroup G]
--|    [NormedSpace ℝ G] {x✝ : MeasurableSpace α} (μ : MeasureTheory.Measure α)
--|    (f : α → G) : G
--|   The Bochner integral
-- `0` for non-integrable functions and for incomplete codomains (`integral_undef`).
declare_well_defined {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (μ : MeasureTheory.Measure α) (f : α → G) :
  MeasureTheory.integral μ f if [CompleteSpace G, MeasureTheory.Integrable f μ]

--| def MeasureTheory.SimpleFunc.toLargerSpace.{u_6, u_7} {β : Type u_6} {γ : Type u_7}
--|    {m m0 : MeasurableSpace β} (hm : m ≤ m0) (f : MeasureTheory.SimpleFunc β γ) :
--|    MeasureTheory.SimpleFunc β γ
--|   Simple function seen as simple function of a larger `MeasurableSpace`.
-- total

/-! ## Tags of operations not declared in this module -/
