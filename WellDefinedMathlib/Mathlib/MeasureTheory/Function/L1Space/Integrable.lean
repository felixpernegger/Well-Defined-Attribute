module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant
public import WellDefinedMathlib.Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import WellDefinedMathlib.Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Function.L1Space.Integrable`

The tags that can first be stated in `Mathlib.MeasureTheory.Function.L1Space.Integrable` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.Integrable.{u_5, u_7} {ε : Type u_5} [TopologicalSpace ε]
--|    [ContinuousENorm ε] {α : Type u_7} {x✝ : MeasurableSpace α} (f : α → ε)
--|    (μ : MeasureTheory.Measure α := by volume_tac) : Prop
--|   `Integrable f μ` means that `f` is measurable and that the integral `∫⁻ a, ‖f a‖ ∂μ` is
--|   finite. `Integrable f` means `Integrable f volume`.
-- Integrability only depends on `f` almost everywhere.
-- trusted: delegation, the body needs `DefinedAt (f x)` for all `x`, the tag gives it almost
-- everywhere
declare_well_defined trusted {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε]
    [ContinuousENorm ε] (f : α → ε) (μ : MeasureTheory.Measure α) :
  MeasureTheory.Integrable f μ if ∀ᶠ x in MeasureTheory.ae μ, DefinedAt (f x)

/-! ## Tags of operations not declared in this module -/
