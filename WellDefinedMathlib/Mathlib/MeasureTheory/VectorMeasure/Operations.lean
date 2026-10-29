module

public import Mathlib.MeasureTheory.VectorMeasure.Operations
import all Mathlib.MeasureTheory.VectorMeasure.Operations
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Restrict

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.VectorMeasure.Operations`

Mirror of `Mathlib.MeasureTheory.VectorMeasure.Operations` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.VectorMeasure.Operations`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.Measure.toSignedMeasure.{u_1} {α : Type u_1} {m : MeasurableSpace α}
--|    (μ : MeasureTheory.Measure α) [hμ : MeasureTheory.IsFiniteMeasure μ] :
--|    MeasureTheory.SignedMeasure α
--|   A finite measure coerced into a real function is a signed measure.
-- total

--| def MeasureTheory.Measure.toENNRealVectorMeasure.{u_1} {α : Type u_1}
--|    {m : MeasurableSpace α} (μ : MeasureTheory.Measure α) :
--|    MeasureTheory.VectorMeasure α ENNReal
--|   A measure is a vector measure over `ℝ≥0∞`.
-- total

--| def MeasureTheory.VectorMeasure.ennrealToMeasure.{u_1} {α : Type u_1}
--|    {x✝ : MeasurableSpace α} (v : MeasureTheory.VectorMeasure α ENNReal) :
--|    MeasureTheory.Measure α
--|   A vector measure over `ℝ≥0∞` is a measure.
-- total

--| def MeasureTheory.VectorMeasure.equivMeasure.{u_1} {α : Type u_1} [MeasurableSpace α] :
--|    MeasureTheory.VectorMeasure α ENNReal ≃ MeasureTheory.Measure α
--|   The equiv between `VectorMeasure α ℝ≥0∞` and `Measure α` formed by
--|   `MeasureTheory.VectorMeasure.ennrealToMeasure` and
--|   `MeasureTheory.Measure.toENNRealVectorMeasure`.
-- total

--| def MeasureTheory.VectorMeasure.map.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {mα : MeasurableSpace α} [MeasurableSpace β] {M : Type u_3} [AddCommMonoid M]
--|    [TopologicalSpace M] (v : MeasureTheory.VectorMeasure α M) (f : α → β) :
--|    MeasureTheory.VectorMeasure β M
--|   The pushforward of a vector measure along a function.
-- `0` for non-measurable `f` (`map_not_measurable`), undocumented.
declare_well_defined {α β M : Type*} [MeasurableSpace α] [MeasurableSpace β] [AddCommMonoid M]
    [TopologicalSpace M] (v : MeasureTheory.VectorMeasure α M) (f : α → β) :
  MeasureTheory.VectorMeasure.map v f if Measurable f

--| def MeasureTheory.VectorMeasure.mapRange.{u_1, u_3, u_4} {α : Type u_1}
--|    {mα : MeasurableSpace α} {M : Type u_3} [AddCommMonoid M] [TopologicalSpace M]
--|    {N : Type u_4} [AddCommMonoid N] [TopologicalSpace N]
--|    (v : MeasureTheory.VectorMeasure α M) (f : M →+ N) (hf : Continuous ⇑f) :
--|    MeasureTheory.VectorMeasure α N
--|   Given a vector measure `v` on `M` and a continuous `AddMonoidHom` `f : M → N`, `f ∘ v` is a
--|   vector measure on `N`.
-- total

--| def MeasureTheory.VectorMeasure.mapRangeHom.{u_3, u_4, u_5} {M : Type u_3}
--|    [AddCommMonoid M] [TopologicalSpace M] {N : Type u_4} [AddCommMonoid N]
--|    [TopologicalSpace N] [ContinuousAdd M] [ContinuousAdd N] {α : Type u_5}
--|    [MeasurableSpace α] (f : M →+ N) (hf : Continuous ⇑f) :
--|    MeasureTheory.VectorMeasure α M →+ MeasureTheory.VectorMeasure α N
--|   Given a continuous `AddMonoidHom` `f : M → N`, `mapRangeHom` is the `AddMonoidHom` mapping the
--|   vector measure `v` on `M` to the vector measure `f ∘ v` on `N`.
-- total

--| def MeasureTheory.VectorMeasure.mapRangeL.{u_3, u_4, u_5, u_6} {M : Type u_3}
--|    [AddCommMonoid M] [TopologicalSpace M] {N : Type u_4} [AddCommMonoid N]
--|    [TopologicalSpace N] {R : Type u_5} [Semiring R] [Module R M] [Module R N]
--|    [ContinuousConstSMul R M] [ContinuousConstSMul R N] [ContinuousAdd M]
--|    [ContinuousAdd N] {α : Type u_6} [MeasurableSpace α] (f : M →L[R] N) :
--|    MeasureTheory.VectorMeasure α M →ₗ[R] MeasureTheory.VectorMeasure α N
--|   Given a continuous linear map `f : M → N`, `mapRangeL` is the linear map mapping the vector
--|   measure `v` on `M` to the vector measure `f ∘ v` on `N`.
-- total

--| def MeasureTheory.VectorMeasure.mapRangeₗ.{u_3, u_4, u_5, u_6} {M : Type u_3}
--|    [AddCommMonoid M] [TopologicalSpace M] {N : Type u_4} [AddCommMonoid N]
--|    [TopologicalSpace N] {R : Type u_5} [Semiring R] [Module R M] [Module R N]
--|    [ContinuousConstSMul R M] [ContinuousConstSMul R N] [ContinuousAdd M]
--|    [ContinuousAdd N] {α : Type u_6} [MeasurableSpace α] (f : M →L[R] N) :
--|    MeasureTheory.VectorMeasure α M →ₗ[R] MeasureTheory.VectorMeasure α N
--|   **Alias** of `MeasureTheory.VectorMeasure.mapRangeL`.
--|
--|   ---
--|
--|   Given a continuous linear map `f : M → N`, `mapRangeL` is the linear map mapping the vector
--|   measure `v` on `M` to the vector measure `f ∘ v` on `N`.
-- skip: deprecated alias of `mapRangeL`

--| def MeasureTheory.VectorMeasure.restrict.{u_1, u_3} {α : Type u_1}
--|    {mα : MeasurableSpace α} {M : Type u_3} [AddCommMonoid M] [TopologicalSpace M]
--|    (v : MeasureTheory.VectorMeasure α M) (i : Set α) : MeasureTheory.VectorMeasure α M
--|   The restriction of a vector measure on some set.
-- `0` for non-measurable `i` (`restrict_not_measurable`), undocumented.
declare_well_defined {α M : Type*} [MeasurableSpace α] [AddCommMonoid M] [TopologicalSpace M]
    (v : MeasureTheory.VectorMeasure α M) (i : Set α) :
  MeasureTheory.VectorMeasure.restrict v i if MeasurableSet i

--| def MeasureTheory.VectorMeasure.mapGm.{u_2, u_3, u_4} {β : Type u_2} [MeasurableSpace β]
--|    {M : Type u_3} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
--|    {α : Type u_4} [MeasurableSpace α] (f : α → β) :
--|    MeasureTheory.VectorMeasure α M →+ MeasureTheory.VectorMeasure β M
--|   `VectorMeasure.map` as an additive monoid homomorphism.
-- `VectorMeasure.map` as an additive hom: `0` for non-measurable `f`.
declare_well_defined {α β M : Type*} [MeasurableSpace α] [MeasurableSpace β] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (f : α → β) :
  MeasureTheory.VectorMeasure.mapGm (M := M) f if Measurable f

--| def MeasureTheory.VectorMeasure.restrictGm.{u_3, u_4} {M : Type u_3} [AddCommMonoid M]
--|    [TopologicalSpace M] [ContinuousAdd M] {α : Type u_4} [MeasurableSpace α]
--|    (i : Set α) : MeasureTheory.VectorMeasure α M →+ MeasureTheory.VectorMeasure α M
--|   `VectorMeasure.restrict` as an additive monoid homomorphism.
-- `VectorMeasure.restrict` as an additive hom: `0` for non-measurable `i`.
declare_well_defined {α M : Type*} [MeasurableSpace α] [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (i : Set α) :
  MeasureTheory.VectorMeasure.restrictGm (M := M) i if MeasurableSet i

--| def MeasureTheory.VectorMeasure.mapₗ.{u_1, u_2, u_3, u_4} {α : Type u_1} {β : Type u_2}
--|    {m : MeasurableSpace α} [MeasurableSpace β] {M : Type u_3} [AddCommMonoid M]
--|    [TopologicalSpace M] {R : Type u_4} [Semiring R] [Module R M]
--|    [ContinuousConstSMul R M] [ContinuousAdd M] (f : α → β) :
--|    MeasureTheory.VectorMeasure α M →ₗ[R] MeasureTheory.VectorMeasure β M
--|   `VectorMeasure.map` as a linear map.
-- `VectorMeasure.map` as a linear map: `0` for non-measurable `f`.
declare_well_defined {α β M R : Type*} [MeasurableSpace α] [MeasurableSpace β] [AddCommMonoid M]
    [TopologicalSpace M] [Semiring R] [Module R M] [ContinuousConstSMul R M] [ContinuousAdd M]
    (f : α → β) (v : MeasureTheory.VectorMeasure α M) :
  MeasureTheory.VectorMeasure.mapₗ (R := R) f v if Measurable f

--| def MeasureTheory.VectorMeasure.restrictₗ.{u_1, u_3, u_4} {α : Type u_1}
--|    {m : MeasurableSpace α} {M : Type u_3} [AddCommMonoid M] [TopologicalSpace M]
--|    {R : Type u_4} [Semiring R] [Module R M] [ContinuousConstSMul R M] [ContinuousAdd M]
--|    (i : Set α) : MeasureTheory.VectorMeasure α M →ₗ[R] MeasureTheory.VectorMeasure α M
--|   `VectorMeasure.restrict` as an additive monoid homomorphism.
-- `VectorMeasure.restrict` as a linear map: `0` for non-measurable `i`.
declare_well_defined {α M R : Type*} [MeasurableSpace α] [AddCommMonoid M] [TopologicalSpace M]
    [Semiring R] [Module R M] [ContinuousConstSMul R M] [ContinuousAdd M] (i : Set α)
    (v : MeasureTheory.VectorMeasure α M) :
  MeasureTheory.VectorMeasure.restrictₗ (R := R) i v if MeasurableSet i

--| def MeasureTheory.VectorMeasure.trim.{u_1, u_3} {α : Type u_1} {M : Type u_3}
--|    [AddCommMonoid M] [TopologicalSpace M] {m n : MeasurableSpace α}
--|    (v : MeasureTheory.VectorMeasure α M) (hle : m ≤ n) :
--|    MeasureTheory.VectorMeasure α M
--|   Restriction of a vector measure onto a sub-σ-algebra.
-- total

/-! ## Tags of operations not declared in this module -/
