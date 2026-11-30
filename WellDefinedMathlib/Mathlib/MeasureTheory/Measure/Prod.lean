module

public import Mathlib.MeasureTheory.Measure.Prod
import all Mathlib.MeasureTheory.Measure.Prod
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Count
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.HausdorffDistance
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Measure.Prod`

Mirror of `Mathlib.MeasureTheory.Measure.Prod` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.MeasureTheory.Measure.Prod`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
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

--| instance MeasureTheory.Measure.prod.measureSpace.{u_4, u_5} {α : Type u_4} {β : Type u_5}
--|    [MeasureTheory.MeasureSpace α] [MeasureTheory.MeasureSpace β] :
--|    MeasureTheory.MeasureSpace (α × β)

--| def MeasureTheory.Measure.FiniteSpanningSetsIn.prod.{u_1, u_2} {α : Type u_1}
--|    {β : Type u_2} [MeasurableSpace α] [MeasurableSpace β] {μ : MeasureTheory.Measure α}
--|    {ν : MeasureTheory.Measure β} {C : Set (Set α)} {D : Set (Set β)}
--|    (hμ : μ.FiniteSpanningSetsIn C) (hν : ν.FiniteSpanningSetsIn D) :
--|    (μ.prod ν).FiniteSpanningSetsIn (Set.image2 (fun x1 x2 ↦ x1 ×ˢ x2) C D)
--|   `μ.prod ν` has finite spanning sets in rectangles of finite spanning sets.
-- total

--| def MeasureTheory.Measure.fst.{u_1, u_2} {α : Type u_1} {β : Type u_2} [MeasurableSpace α]
--|    [MeasurableSpace β] (ρ : MeasureTheory.Measure (α × β)) : MeasureTheory.Measure α
--|   Marginal measure on `α` obtained from a measure `ρ` on `α × β`, defined by `ρ.map Prod.fst`.
-- total

--| def MeasureTheory.Measure.snd.{u_1, u_2} {α : Type u_1} {β : Type u_2} [MeasurableSpace α]
--|    [MeasurableSpace β] (ρ : MeasureTheory.Measure (α × β)) : MeasureTheory.Measure β
--|   Marginal measure on `β` obtained from a measure on `ρ` `α × β`, defined by `ρ.map Prod.snd`.
-- total

/-! ## Tags of operations not declared in this module -/
