module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import all Mathlib.Algebra.Order.Archimedean.Real.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Order.Round
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.Order.Archimedean.Real.Basic`

Mirror of `Mathlib.Algebra.Order.Archimedean.Real.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Algebra.Order.Archimedean.Real.Basic`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance Real.instFloorRing : FloorRing ℝ

--| instance Real.instSupSet : SupSet ℝ

--| instance Real.instInfSet : InfSet ℝ

--| instance Real.instConditionallyCompleteLinearOrder : ConditionallyCompleteLinearOrder ℝ

/-! ## Tags of operations not declared in this module -/

declare_well_defined (s : Set ℝ) : sSup s if [s.Nonempty, BddAbove s]

declare_well_defined (s : Set ℝ) : sInf s if [s.Nonempty, BddBelow s] by
  · exact h_wd_1.neg
  · exact bddAbove_neg.2 h_wd_2

declare_well_defined {ι : Sort*} (f : ι → ℝ) : iSup f if
    [Nonempty ι, BddAbove (Set.range f)] by
  · have := h_wd_1
    exact Set.range_nonempty f

declare_well_defined {ι : Sort*} (f : ι → ℝ) : iInf f if
    [Nonempty ι, BddBelow (Set.range f)] by
  · have := h_wd_1
    exact Set.range_nonempty f
