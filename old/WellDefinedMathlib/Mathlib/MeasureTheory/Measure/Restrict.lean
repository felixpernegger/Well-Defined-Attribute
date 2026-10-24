import Mathlib.MeasureTheory.Measure.Restrict
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Algebra.Hom
import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic
import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlib.Mathlib.LinearAlgebra.Span.Defs
import WellDefinedMathlib.Mathlib.MeasureTheory.OuterMeasure.AE

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Measure.Restrict`

Mirror of `Mathlib.MeasureTheory.Measure.Restrict` (see `old/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.MeasureTheory.Measure.Restrict`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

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
  MeasureTheory.NullMeasurableSet {x | p x} MeasureTheory.MeasureSpace.volume

/-! ## Tags of operations not declared in this module -/
