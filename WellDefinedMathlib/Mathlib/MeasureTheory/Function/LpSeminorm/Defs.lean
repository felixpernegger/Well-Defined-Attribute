module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import all Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.MeasureTheory.Constructions.Pi
public import WellDefinedMathlib.Mathlib.Order.Filter.ENNReal

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Function.LpSeminorm.Defs`

Mirror of `Mathlib.MeasureTheory.Function.LpSeminorm.Defs` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.Function.LpSeminorm.Defs`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.eLpNorm'.{u_1, u_2} {α : Type u_1} {ε : Type u_2} [ENorm ε]
--|    {x✝ : MeasurableSpace α} (f : α → ε) (q : ℝ) (μ : MeasureTheory.Measure α) : ENNReal
--|   `(∫ ‖f a‖^q ∂μ) ^ (1/q)`, which is a seminorm on the space of measurable functions for which
--|   this quantity is finite.
--|
--|   Note: this is a purely auxiliary quantity; lemmas about `eLpNorm'` should only be used to
--|   prove results about `eLpNorm`; every `eLpNorm'` lemma should have a `eLpNorm` version.
-- `(∫ ‖f a‖^q ∂μ) ^ (1/q)` uses `1 / 0 = 0` for `q = 0`, and is no seminorm for `q < 0`.
declare_well_defined {α ε : Type*} [ENorm ε] [MeasurableSpace α] (f : α → ε) (q : ℝ)
    (μ : MeasureTheory.Measure α) :
  MeasureTheory.eLpNorm' f q μ if 0 < q

--| def MeasureTheory.eLpNormEssSup.{u_1, u_2} {α : Type u_1} {ε : Type u_2}
--|    {m0 : MeasurableSpace α} [ENorm ε] (f : α → ε) (μ : MeasureTheory.Measure α) :
--|    ENNReal
--|   seminorm for `ℒ∞`, equal to the essential supremum of `‖f‖`.
-- The essential supremum in the complete lattice `ℝ≥0∞`.
-- total

--| def MeasureTheory.eLpNorm.{u_1, u_2} {α : Type u_1} {ε : Type u_2} [ENorm ε]
--|    [TopologicalSpace ε] {x✝ : MeasurableSpace α} (f : α → ε) (p : ENNReal)
--|    (μ : MeasureTheory.Measure α := by volume_tac) : ENNReal
--|   `ℒp` seminorm, for almost everywhere strongly measurable functions, equal to `0` for `p=0`, to
--|   `(∫ ‖f a‖^p ∂μ) ^ (1/p)` for `0 < p < ∞` and to `essSup ‖f‖ μ` for `p = ∞`. For not almost
--|   everywhere strongly measurable functions, it is defined to be ∞.
-- Questionable: `∞` for functions that are not a.e. strongly measurable is
-- documented, though the lower integral of `‖f‖ₑ ^ p` exists for them.
declare_well_defined {α ε : Type*} [ENorm ε] [TopologicalSpace ε] [MeasurableSpace α]
    (f : α → ε) (p : ENNReal) (μ : MeasureTheory.Measure α) :
  MeasureTheory.eLpNorm f p μ if MeasureTheory.AEStronglyMeasurable f μ by
  · exact ENNReal.toReal_pos ‹_› ‹_›

--| def MeasureTheory.MemLp.{u_1, u_2} {α : Type u_1} {ε : Type u_2} {m0 : MeasurableSpace α}
--|    [ENorm ε] [TopologicalSpace ε] (f : α → ε) (p : ENNReal)
--|    (μ : MeasureTheory.Measure α := by volume_tac) : Prop
--|   The property that `f : α → E` is a.e. strongly measurable and `(∫ ‖f a‖ ^ p ∂μ) ^ (1/p)` is
--|   finite if `p < ∞`, or `essSup ‖f‖ < ∞` if `p = ∞`.
-- total

--| def MeasureTheory.lpNorm.{u_1, u_3} {α : Type u_1} {E : Type u_3} {m0 : MeasurableSpace α}
--|    [NormedAddCommGroup E] (f : α → E) (p : ENNReal) (μ : MeasureTheory.Measure α) : ℝ
--|   Real-valued `ℒp` seminorm, equal to `0` for `p = 0`, to `(∫ ‖f a‖^p ∂μ) ^ p⁻¹` for `0 < p < ∞`
--|   and to `essSup ‖f‖ μ` for `p = ∞`.
--|
--|   This is well-defined only if `MemLp f p μ`. Otherwise, it equals `0`.
-- The docstring: "This is well-defined only if `MemLp f p μ`. Otherwise, it equals `0`."
declare_well_defined {α E : Type*} [NormedAddCommGroup E] [MeasurableSpace α] (f : α → E)
    (p : ENNReal) (μ : MeasureTheory.Measure α) :
  MeasureTheory.lpNorm f p μ if MeasureTheory.MemLp f p μ by
  · exact h_wd.aestronglyMeasurable
  · exact h_wd.ne

/-! ## Tags of operations not declared in this module -/
