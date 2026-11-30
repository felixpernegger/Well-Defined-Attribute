module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import all Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic`

Mirror of `Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.condExp.{u_5, u_6} {α : Type u_5} {E : Type u_6} (m : MeasurableSpace α)
--|    {m₀ : MeasurableSpace α} [NormedAddCommGroup E] [NormedSpace ℝ E]
--|    (μ : MeasureTheory.Measure α) (f : α → E) : α → E
--|   Conditional expectation of a function, with notation `μ[f | m]`.
--|
--|   It is defined as 0 if any one of the following conditions is true:
--|   - `m` is not a sub-σ-algebra of `m₀`,
--|   - `μ` is not σ-finite with respect to `m`,
--|   - `f` is not integrable.
--|
--|   [Wikidata Q772232](https://www.wikidata.org/wiki/Q772232)
-- "It is defined as 0" if `m` is not a sub-σ-algebra, `μ.trim` is not σ-finite or `f` is not
-- integrable (`condExp_of_not_le`, `condExp_of_not_sigmaFinite`, `condExp_of_not_integrable`).
-- `CompleteSpace E` (undocumented): otherwise the `condExpL1` of a function that is not
-- `m`-strongly measurable is junk (checked since Mathlib v4.36.0 made `condExp` a plain `def`).
declare_well_defined {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m₀ : MeasurableSpace α} (m : MeasurableSpace α) (μ : @MeasureTheory.Measure α m₀)
    (f : α → E) :
  MeasureTheory.condExp m μ f if
    [CompleteSpace E, ∃ hm : m ≤ m₀, MeasureTheory.SigmaFinite (μ.trim hm),
      MeasureTheory.Integrable f μ] by
  exact h_wd_1

/-! ## Tags of operations not declared in this module -/
