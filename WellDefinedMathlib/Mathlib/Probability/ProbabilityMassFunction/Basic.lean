module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
import all Mathlib.Probability.ProbabilityMassFunction.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Restrict

/-!
# Well-definedness tags for `Mathlib.Probability.ProbabilityMassFunction.Basic`

Mirror of `Mathlib.Probability.ProbabilityMassFunction.Basic` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Probability.ProbabilityMassFunction.Basic`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def PMF.{u} (α : Type u) : Type u
--|   A probability mass function, or discrete probability measures is a function `α → ℝ≥0∞` such
--|   that the values have (infinite) sum `1`.
-- total

--| instance PMF.instFunLike.{u_1} {α : Type u_1} : FunLike (PMF α) α ENNReal

--| def PMF.support.{u_1} {α : Type u_1} (p : PMF α) : Set α
--|   The support of a `PMF` is the set where it is nonzero.
-- total

--| def PMF.toOuterMeasure.{u_1} {α : Type u_1} (p : PMF α) : MeasureTheory.OuterMeasure α
--|   Construct an `OuterMeasure` from a `PMF`, by assigning measure to each set `s : Set α` equal
--|   to the sum of `p x` for each `x ∈ α`.
-- total

--| def PMF.toMeasure.{u_1} {α : Type u_1} [MeasurableSpace α] (p : PMF α) :
--|    MeasureTheory.Measure α
--|   Since every set is Carathéodory-measurable under `PMF.toOuterMeasure`, we can further extend
--|   this `OuterMeasure` to a `Measure` on `α`.
-- total

--| def MeasureTheory.Measure.toPMF.{u_1} {α : Type u_1} [Countable α] [MeasurableSpace α]
--|    [MeasurableSingletonClass α] (μ : MeasureTheory.Measure α)
--|    [h : MeasureTheory.IsProbabilityMeasure μ] : PMF α
--|   Given that `α` is a countable, measurable space with all singleton sets measurable, we can
--|   convert any probability measure into a `PMF`, where the mass of a point is the measure of the
--|   singleton set under the original measure.
-- `[IsProbabilityMeasure μ]` is in the signature.
-- total

/-! ## Tags of operations not declared in this module -/
