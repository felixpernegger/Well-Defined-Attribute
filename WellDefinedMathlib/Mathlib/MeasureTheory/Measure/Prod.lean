module

public import Mathlib.MeasureTheory.Measure.Prod
import all Mathlib.MeasureTheory.Measure.Prod
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Function.SimpleFunc
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.HausdorffDistance
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Measure.Prod`

The tags that can first be stated in `Mathlib.MeasureTheory.Measure.Prod` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.Measure.prod.{u_4, u_5} {α : Type u_4} {β : Type u_5}
--|    [MeasurableSpace α] [MeasurableSpace β] (μ : MeasureTheory.Measure α)
--|    (ν : MeasureTheory.Measure β) : MeasureTheory.Measure (α × β)
--|   The binary product of measures. They are defined for arbitrary measures, but we basically
--|   prove all properties under the assumption that at least one of them is s-finite.
-- Questionable: "defined for arbitrary measures", but the kernel `x ↦ map (Prod.mk x) ν` of the
-- `bind` need not be measurable unless `ν` is s-finite, and `prod_apply`/`prod_prod` need it.
declare_well_defined {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : MeasureTheory.Measure α) (ν : MeasureTheory.Measure β) :
  MeasureTheory.Measure.prod μ ν if MeasureTheory.SFinite ν by
  exact measurable_prodMk_left.aemeasurable

/-! ## Tags of operations not declared in this module -/
