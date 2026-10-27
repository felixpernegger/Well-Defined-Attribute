import LiveLeanTriathlonSorry.Mathlib.Topology.Connected.Basic
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlibNew.Mathlib.Order.Filter.Cofinite
import WellDefinedMathlibNew.Mathlib.Order.Interval.Multiset
import WellDefinedMathlibNew.Mathlib.Order.SuccPred.Basic
import WellDefinedMathlibNew.Mathlib.Order.UpperLower.Closure
import WellDefinedMathlibNew.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Topology.Connected.Basic`

Mirror of `LiveLeanTriathlonSorry.Mathlib.Topology.Connected.Basic` (see `new/scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`LiveLeanTriathlonSorry.Mathlib.Topology.Connected.Basic`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def connectedComponentsIn.{u_1} {α : Type u_1} [TopologicalSpace α] (s : Set α) :
--|    Set (Set α)
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined {α : Type*} [TopologicalSpace α] (s : Set α) : connectedComponentsIn s if []

/-! ## Tags of operations not declared in this module -/
