module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import all Mathlib.MeasureTheory.Integral.Bochner.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.SetToL1.Function

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Integral.Bochner.Basic`

Mirror of `Mathlib.MeasureTheory.Integral.Bochner.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.Integral.Bochner.Basic`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.integral.{u_6, u_7} {α : Type u_6} {G : Type u_7} [NormedAddCommGroup G]
--|    [NormedSpace ℝ G] {x✝ : MeasurableSpace α} (μ : MeasureTheory.Measure α)
--|    (f : α → G) : G
--|   The Bochner integral
-- `0` for non-integrable functions and for incomplete codomains (`integral_undef`). Only depends
-- on `f` almost everywhere.
-- trusted: delegation, the body needs `DefinedAt (f x)` for all `x`, the tag gives it almost
-- everywhere
declare_well_defined trusted {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (μ : MeasureTheory.Measure α) (f : α → G) :
  MeasureTheory.integral μ f if
    [CompleteSpace G, ∀ᶠ x in MeasureTheory.ae μ, DefinedAt (f x), MeasureTheory.Integrable f μ]

--| def MeasureTheory.SimpleFunc.toLargerSpace.{u_6, u_7} {β : Type u_6} {γ : Type u_7}
--|    {m m0 : MeasurableSpace β} (hm : m ≤ m0) (f : MeasureTheory.SimpleFunc β γ) :
--|    MeasureTheory.SimpleFunc β γ
--|   Simple function seen as simple function of a larger `MeasurableSpace`.
-- total

/-! ## Tags of operations not declared in this module -/
