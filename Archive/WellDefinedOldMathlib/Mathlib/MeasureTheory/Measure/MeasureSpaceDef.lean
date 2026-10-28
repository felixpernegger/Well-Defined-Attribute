import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Algebra.Subalgebra.Lattice
import WellDefinedOldMathlib.Mathlib.Data.Nat.Prime.Defs
import WellDefinedOldMathlib.Mathlib.Dynamics.PeriodicPts.Defs
import WellDefinedOldMathlib.Mathlib.GroupTheory.Coset.Defs
import WellDefinedOldMathlib.Mathlib.MeasureTheory.OuterMeasure.AE
import WellDefinedOldMathlib.Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Measure.MeasureSpaceDef`

Mirror of `Mathlib.MeasureTheory.Measure.MeasureSpaceDef` (see `Archive/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.Measure.MeasureSpaceDef`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| instance MeasureTheory.Measure.instFunLike.{u_1} {α : Type u_1} [MeasurableSpace α] :
--|    FunLike (MeasureTheory.Measure α) (Set α) ENNReal

--| def MeasureTheory.Measure.real.{u_5} {α : Type u_5} {m : MeasurableSpace α}
--|    (μ : MeasureTheory.Measure α) (s : Set α) : ℝ
--|   The real-valued version of a measure. Maps infinite measure sets to zero. Use as `μ.real s`.
--|   The API is developed in `Mathlib/MeasureTheory/Measure/Real.lean`.
-- Questionable: "Maps infinite measure sets to zero" is documented (the
-- `ENNReal.toReal ∞ = 0` junk).
declare_well_defined {α : Type*} {m : MeasurableSpace α} (μ : MeasureTheory.Measure α)
    (s : Set α) :
  MeasureTheory.Measure.real μ s if μ s ≠ ⊤

--| def MeasureTheory.Measure.ofMeasurable.{u_1} {α : Type u_1} [MeasurableSpace α]
--|    (m : (s : Set α) → MeasurableSet s → ENNReal) (m0 : m ∅ ⋯ = 0)
--|    (mU :
--|      ∀ ⦃f : ℕ → Set α⦄ (h : ∀ (i : ℕ), MeasurableSet (f i)),
--|        Pairwise (Function.onFun Disjoint f) → m (⋃ i, f i) ⋯ = ∑' (i : ℕ), m (f i) ⋯) :
--|    MeasureTheory.Measure α
--|   Obtain a measure by giving a countably additive function that sends `∅` to `0`.
-- total

--| def MeasureTheory.toMeasurable.{u_5} {α : Type u_5} [MeasurableSpace α]
--|    (μ : MeasureTheory.Measure α) (s : Set α) : Set α
--|   A measurable set `t ⊇ s` such that `μ t = μ s`. It even satisfies `μ (t ∩ u) = μ (s ∩ u)` for
--|   any measurable set `u` if `μ s ≠ ∞`, see `measure_toMeasurable_inter`. This property holds
--|   without the assumption `μ s ≠ ∞` when the space is s-finite (for example σ-finite); see
--|   `measure_toMeasurable_inter_of_sFinite`. If `s` is a null measurable set, then we also have `t
--|   =ᵐ[μ] s`, see `NullMeasurableSet.toMeasurable_ae_eq`. This notion is sometimes called a
--|   "measurable hull" in the literature.
-- total

--| def AEMeasurable.{u_1, u_2} {α : Type u_1} {β : Type u_2} [MeasurableSpace β]
--|    {_m : MeasurableSpace α} (f : α → β)
--|    (μ : MeasureTheory.Measure α := by volume_tac) : Prop
--|   A function is almost everywhere measurable if it coincides almost everywhere with a measurable
--|   function.
--|
--|   A similar notion is `MeasureTheory.NullMeasurable`. That notion is equivalent to
--|   `AEMeasurable` if the σ-algebra on the codomain is countably generated, but weaker in general.
-- total

--| def AEMeasurable.mk.{u_1, u_2} {α : Type u_1} {β : Type u_2} {m : MeasurableSpace α}
--|    [MeasurableSpace β] {μ : MeasureTheory.Measure α} (f : α → β)
--|    (h : AEMeasurable f μ) : α → β
--|   Given an almost everywhere measurable function `f`, associate to it a measurable function that
--|   coincides with it almost everywhere. `f` is explicit in the definition to make sure that it
--|   shows in pretty-printing.
-- The proof argument `AEMeasurable f μ` guards the domain.
-- total

/-! ## Tags of operations not declared in this module -/
