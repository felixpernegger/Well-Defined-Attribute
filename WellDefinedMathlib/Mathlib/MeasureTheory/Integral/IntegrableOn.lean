module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Integral.IntegrableOn`

The tags that can first be stated in `Mathlib.MeasureTheory.Integral.IntegrableOn` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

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

/-! ## Tags of operations not declared in this module -/
