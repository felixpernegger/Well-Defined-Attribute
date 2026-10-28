import Mathlib.Algebra.Order.Archimedean.Real.Basic
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Pointwise.Set.Basic
import WellDefinedMathlibNew.Mathlib.Algebra.Order.Round
import WellDefinedMathlibNew.Mathlib.Data.PNat.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.Order.Archimedean.Real.Basic`

Mirror of `Mathlib.Algebra.Order.Archimedean.Real.Basic` (see `new/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Algebra.Order.Archimedean.Real.Basic`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| instance Real.instFloorRing : FloorRing ℝ

--| instance Real.instSupSet : SupSet ℝ

--| instance Real.instInfSet : InfSet ℝ

--| instance Real.instConditionallyCompleteLinearOrder : ConditionallyCompleteLinearOrder ℝ

/-! ## Tags of operations not declared in this module -/

declare_well_defined (s : Set ℝ) : sSup s if [s.Nonempty, BddAbove s]

declare_well_defined trusted (s : Set ℝ) : sInf s if [s.Nonempty, BddBelow s]

declare_well_defined trusted {ι : Sort*} (f : ι → ℝ) : iSup f if
    [Nonempty ι, BddAbove (Set.range f)]

declare_well_defined trusted {ι : Sort*} (f : ι → ℝ) : iInf f if
    [Nonempty ι, BddBelow (Set.range f)]
