module

public import Mathlib.MeasureTheory.Constructions.Pi
import all Mathlib.MeasureTheory.Constructions.Pi
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Sort
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Prod

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Constructions.Pi`

Mirror of `Mathlib.MeasureTheory.Constructions.Pi` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.MeasureTheory.Constructions.Pi`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.piPremeasure.{u_1, u_3} {ι : Type u_1} {α : ι → Type u_3} [Fintype ι]
--|    (m : (i : ι) → MeasureTheory.OuterMeasure (α i)) (s : Set ((i : ι) → α i)) : ENNReal
--|   An upper bound for the measure in a finite product space. It is defined by taking the image of
--|   the set under all projections, and taking the product of the measures of these images. For
--|   measurable boxes it is equal to the correct measure.
-- The documented upper bound `∏ i, m i (eval i '' s)`, not claimed to be a measure.
-- total

--| def MeasureTheory.OuterMeasure.pi.{u_1, u_3} {ι : Type u_1} {α : ι → Type u_3} [Fintype ι]
--|    (m : (i : ι) → MeasureTheory.OuterMeasure (α i)) :
--|    MeasureTheory.OuterMeasure ((i : ι) → α i)
--|   `OuterMeasure.pi m` is the finite product of the outer measures `{m i | i : ι}`. It is defined
--|   to be the maximal outer measure `n` with the property that `n (pi univ s) ≤ ∏ i, m i (s i)`,
--|   where `pi univ s` is the product of the sets `{s i | i : ι}`.
-- The maximal outer measure bounded on boxes, as documented.
-- total

--| def MeasureTheory.Measure.tprod.{u_4, u_5} {δ : Type u_4} {X : δ → Type u_5}
--|    [(i : δ) → MeasurableSpace (X i)] (l : List δ)
--|    (μ : (i : δ) → MeasureTheory.Measure (X i)) : MeasureTheory.Measure (List.TProd X l)
--|   A product of measures in `tprod α l`.
-- Questionable: iterated `Measure.prod`, which is tagged `SFinite ν`; the
-- tail products are s-finite when the factors are.
-- trusted: false obligation, the recursive call `tprod l μ` is checked as an arbitrary measure
declare_well_defined trusted {δ : Type*} {X : δ → Type*} [∀ i, MeasurableSpace (X i)] (l : List δ)
    (μ : ∀ i, MeasureTheory.Measure (X i)) :
  MeasureTheory.Measure.tprod l μ if ∀ i ∈ l, MeasureTheory.SFinite (μ i)

--| def MeasureTheory.Measure.pi'.{u_1, u_3} {ι : Type u_1} {α : ι → Type u_3} [Fintype ι]
--|    [(i : ι) → MeasurableSpace (α i)] (μ : (i : ι) → MeasureTheory.Measure (α i))
--|    [Encodable ι] : MeasureTheory.Measure ((i : ι) → α i)
--|   The product measure on an encodable finite type, defined by mapping `Measure.tprod` along the
--|   equivalence `MeasurableEquiv.piMeasurableEquivTProd`. The definition
--|   `MeasureTheory.Measure.pi` should be used instead of this one.
-- skip: implementation detail of `Measure.pi` ("`Measure.pi` should be used instead")

--| def MeasureTheory.Measure.pi.{u_4, u_5} {ι : Type u_4} {α : ι → Type u_5} [Fintype ι]
--|    [(i : ι) → MeasurableSpace (α i)] (μ : (i : ι) → MeasureTheory.Measure (α i)) :
--|    MeasureTheory.Measure ((i : ι) → α i)
--|   `Measure.pi μ` is the finite product of the measures `{μ i | i : ι}`. It is defined to be
--|   measure corresponding to `MeasureTheory.OuterMeasure.pi`.
-- Questionable: the module docstring calls it "the product of finitely many
-- σ-finite measures"; the definition (maximal product) applies to any measures, but `pi_pi` and
-- all of its API assume σ-finiteness, as `Measure.prod` (tagged `SFinite ν`).
declare_well_defined {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, MeasureTheory.Measure (α i)) :
  MeasureTheory.Measure.pi μ if ∀ i, MeasureTheory.SigmaFinite (μ i)

--| instance MeasureTheory.MeasureSpace.pi.{u_1, u_4} {ι : Type u_1} [Fintype ι] {α : ι → Type u_4}
--|    [(i : ι) → MeasureTheory.MeasureSpace (α i)] :
--|    MeasureTheory.MeasureSpace ((i : ι) → α i)

--| def MeasureTheory.Measure.FiniteSpanningSetsIn.pi.{u_1, u_3} {ι : Type u_1}
--|    {α : ι → Type u_3} [Fintype ι] [(i : ι) → MeasurableSpace (α i)]
--|    {μ : (i : ι) → MeasureTheory.Measure (α i)} {C : (i : ι) → Set (Set (α i))}
--|    (hμ : (i : ι) → (μ i).FiniteSpanningSetsIn (C i)) :
--|    (MeasureTheory.Measure.pi μ).FiniteSpanningSetsIn (Set.univ.pi '' Set.univ.pi C)
--|   `Measure.pi μ` has finite spanning sets in rectangles of finite spanning sets.
-- total

/-! ## Tags of operations not declared in this module -/
