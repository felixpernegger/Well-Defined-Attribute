module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import all Mathlib.MeasureTheory.Function.L1Space.Integrable
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Operator.Mul
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant
public import WellDefinedMathlib.Mathlib.MeasureTheory.Function.LpSpace.Basic
public import WellDefinedMathlib.Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Function.L1Space.Integrable`

Mirror of `Mathlib.MeasureTheory.Function.L1Space.Integrable` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.Function.L1Space.Integrable`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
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

--| def MeasureTheory.withDensitySMulLI.{u_1, u_7} {α : Type u_1} {m : MeasurableSpace α}
--|    (μ : MeasureTheory.Measure α) {E : Type u_7} [NormedAddCommGroup E]
--|    [NormedSpace ℝ E] {f : α → NNReal} (f_meas : Measurable f) :
--|    ↥(MeasureTheory.Lp E 1 (μ.withDensity fun x ↦ ↑(f x))) →ₗᵢ[ℝ]
--|      ↥(MeasureTheory.Lp E 1 μ)
--|   The map `u ↦ f • u` is an isometry between the `L^1` spaces for `μ.withDensity f` and `μ`.

/-! ## Tags of operations not declared in this module -/
