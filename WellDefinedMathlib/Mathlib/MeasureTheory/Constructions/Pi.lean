module

public import Mathlib.MeasureTheory.Constructions.Pi
import all Mathlib.MeasureTheory.Constructions.Pi
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Prod

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Constructions.Pi`

The tags that can first be stated in `Mathlib.MeasureTheory.Constructions.Pi` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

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

/-! ## Tags of operations not declared in this module -/
