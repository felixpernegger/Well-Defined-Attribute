module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Order.Floor.Defs
public import WellDefinedMathlib.Mathlib.Data.List.Defs
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.Order.Archimedean.Real.Basic`

The tags that can first be stated in `Mathlib.Algebra.Order.Archimedean.Real.Basic` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

/-! ## Tags of operations not declared in this module -/

declare_well_defined (s : Set ℝ) : sSup s if [s.Nonempty, BddAbove s]

declare_well_defined (s : Set ℝ) : sInf s if [s.Nonempty, BddBelow s] by
  · exact h_wd_1.neg
  · obtain ⟨b, hb⟩ := h_wd_2
    exact ⟨-b, fun x hx => le_neg.mp (hb hx)⟩

declare_well_defined {ι : Sort*} (f : ι → ℝ) : iSup f if
    [Nonempty ι, BddAbove (Set.range f)] by
  · have := h_wd_1
    exact Set.range_nonempty f

declare_well_defined {ι : Sort*} (f : ι → ℝ) : iInf f if
    [Nonempty ι, BddBelow (Set.range f)] by
  · have := h_wd_1
    exact Set.range_nonempty f
