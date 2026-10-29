module

public import LiveLeanTriathlonSorry.Mathlib.Topology.Connected.Basic
import all LiveLeanTriathlonSorry.Mathlib.Topology.Connected.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Order.Filter.Cofinite
public import WellDefinedMathlib.Mathlib.Order.Interval.Multiset
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Topology.Connected.Basic`

Mirror of `LiveLeanTriathlonSorry.Mathlib.Topology.Connected.Basic` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`LiveLeanTriathlonSorry.Mathlib.Topology.Connected.Basic`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def connectedComponentsIn.{u_1} {α : Type u_1} [TopologicalSpace α] (s : Set α) :
--|    Set (Set α)
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined {α : Type*} [TopologicalSpace α] (s : Set α) : connectedComponentsIn s if []

/-! ## Tags of operations not declared in this module -/
