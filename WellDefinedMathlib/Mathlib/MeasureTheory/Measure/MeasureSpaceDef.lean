module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Expect
public import WellDefinedMathlib.Mathlib.Data.EReal.Inv
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Mathlib.Data.Set.Card
public import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.Bounded

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Measure.MeasureSpaceDef`

The tags that can first be stated in `Mathlib.MeasureTheory.Measure.MeasureSpaceDef` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.Measure.real.{u_5} {α : Type u_5} {m : MeasurableSpace α}
--|    (μ : MeasureTheory.Measure α) (s : Set α) : ℝ
--|   The real-valued version of a measure. Maps infinite measure sets to zero. Use as `μ.real s`.
--|   The API is developed in `Mathlib/MeasureTheory/Measure/Real.lean`.
-- Questionable: "Maps infinite measure sets to zero" is documented (the
-- `ENNReal.toReal ∞ = 0` junk).
declare_well_defined {α : Type*} {m : MeasurableSpace α} (μ : MeasureTheory.Measure α)
    (s : Set α) :
  MeasureTheory.Measure.real μ s if μ s ≠ ⊤

/-! ## Tags of operations not declared in this module -/
