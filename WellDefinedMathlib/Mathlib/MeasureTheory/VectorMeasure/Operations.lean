module

public import Mathlib.MeasureTheory.VectorMeasure.Operations
import all Mathlib.MeasureTheory.VectorMeasure.Operations
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Restrict

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.VectorMeasure.Operations`

The tags that can first be stated in `Mathlib.MeasureTheory.VectorMeasure.Operations` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.VectorMeasure.map.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {mα : MeasurableSpace α} [MeasurableSpace β] {M : Type u_3} [AddCommMonoid M]
--|    [TopologicalSpace M] (v : MeasureTheory.VectorMeasure α M) (f : α → β) :
--|    MeasureTheory.VectorMeasure β M
--|   The pushforward of a vector measure along a function.
-- `0` for non-measurable `f` (`map_not_measurable`), undocumented.
declare_well_defined {α β M : Type*} [MeasurableSpace α] [MeasurableSpace β] [AddCommMonoid M]
    [TopologicalSpace M] (v : MeasureTheory.VectorMeasure α M) (f : α → β) :
  MeasureTheory.VectorMeasure.map v f if Measurable f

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

/-! ## Tags of operations not declared in this module -/
