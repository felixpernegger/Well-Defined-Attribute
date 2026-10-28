import LiveLeanTriathlonSorry.Mathlib.Topology.Connected.Basic
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedOldMathlib.Mathlib.Order.Filter.Cofinite
import WellDefinedOldMathlib.Mathlib.Order.Interval.Multiset
import WellDefinedOldMathlib.Mathlib.Order.SuccPred.Basic
import WellDefinedOldMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedOldMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Topology.Connected.Basic`

Mirror of `LiveLeanTriathlonSorry.Mathlib.Topology.Connected.Basic` (see `Archive/scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`LiveLeanTriathlonSorry.Mathlib.Topology.Connected.Basic`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def connectedComponentsIn.{u_1} {α : Type u_1} [TopologicalSpace α] (s : Set α) :
--|    Set (Set α)
declare_well_defined {α : Type*} [TopologicalSpace α] (s : Set α) : connectedComponentsIn s for body
well_defined_iff {α : Type*} [TopologicalSpace α] (s : Set α) : connectedComponentsIn s if []

/-! ## Tags of operations not declared in this module -/
