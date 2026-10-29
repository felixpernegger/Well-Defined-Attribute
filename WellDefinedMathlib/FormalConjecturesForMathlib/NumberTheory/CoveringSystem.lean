module

public import FormalConjecturesForMathlib.NumberTheory.CoveringSystem
import all FormalConjecturesForMathlib.NumberTheory.CoveringSystem
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import WellDefinedMathlib.Mathlib.Algebra.Group.Submonoid.Membership
public import WellDefinedMathlib.Mathlib.Data.Finset.Lattice.Fold
public import WellDefinedMathlib.Mathlib.Data.Finset.Prod
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.GroupTheory.Subgroup.Center
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.CoveringSystem`

Mirror of `FormalConjecturesForMathlib.NumberTheory.CoveringSystem` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.CoveringSystem`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def CoveringSystem.coset.{u_1} {R : Type u_1} [CommSemiring R] (c : CoveringSystem R)
--|    (i : c.ι) : Set R
-- total

/-! ## Tags of operations not declared in this module -/
