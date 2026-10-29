module

public import Mathlib.MeasureTheory.Measure.Restrict
import all Mathlib.MeasureTheory.Measure.Restrict
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Comap
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Sum

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Measure.Restrict`

Mirror of `Mathlib.MeasureTheory.Measure.Restrict` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.MeasureTheory.Measure.Restrict`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.Measure.restrictₗ.{u_2} {α : Type u_2} {m0 : MeasurableSpace α}
--|    (s : Set α) : MeasureTheory.Measure α →ₗ[ENNReal] MeasureTheory.Measure α
--|   Restrict a measure `μ` to a set `s` as an `ℝ≥0∞`-linear map.
-- total

--| def MeasureTheory.Measure.restrict.{u_2} {α : Type u_2} {_m0 : MeasurableSpace α}
--|    (μ : MeasureTheory.Measure α) (s : Set α) : MeasureTheory.Measure α
--|   Restrict a measure `μ` to a set `s`.
-- total

--| def MeasureTheory.Measure.Subtype.measureSpace.{u_4} {δ : Type u_4}
--|    [MeasureTheory.MeasureSpace δ] {p : δ → Prop} :
--|    MeasureTheory.MeasureSpace (Subtype p)
--|   In a measure space, one can restrict the measure to a subtype to get a new measure space. Not
--|   registered as an instance, as there are other natural choices such as the normalized
--|   restriction for a probability measure, or the subspace measure when restricting to a vector
--|   subspace. Enable locally if needed with `attribute [local instance]
--|   Measure.Subtype.measureSpace`.
-- Questionable: undocumented: `volume.comap Subtype.val` is the junk
-- `0` (`comap_undef`) unless `{x | p x}` is null measurable; tagging a local-instance definition.
declare_well_defined {δ : Type*} [MeasureTheory.MeasureSpace δ] (p : δ → Prop) :
  MeasureTheory.Measure.Subtype.measureSpace (p := p) if
  MeasureTheory.NullMeasurableSet {x | p x} MeasureTheory.MeasureSpace.volume by
  · exact Subtype.val_injective
  · rintro s ⟨t, ht, rfl⟩
    have : Subtype.val '' (Subtype.val ⁻¹' t : Set (Subtype p)) = {x | p x} ∩ t := by
      ext x
      simp [and_comm]
    rw [this]
    exact h_wd.inter ht.nullMeasurableSet

/-! ## Tags of operations not declared in this module -/
