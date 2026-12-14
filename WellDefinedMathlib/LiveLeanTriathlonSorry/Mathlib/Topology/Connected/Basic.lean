module

public import LiveLeanTriathlonSorry.Mathlib.Topology.Connected.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Image
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Topology.Connected.Basic`

The tags that can first be stated in `LiveLeanTriathlonSorry.Mathlib.Topology.Connected.Basic` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def connectedComponentsIn.{u_1} {α : Type u_1} [TopologicalSpace α] (s : Set α) :
--|    Set (Set α)
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined {α : Type*} [TopologicalSpace α] (s : Set α) : connectedComponentsIn s if []

/-! ## Tags of operations not declared in this module -/
