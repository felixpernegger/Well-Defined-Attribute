import FormalConjecturesForMathlib.NumberTheory.CoveringSystem
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Basic
import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Scalar
import WellDefinedMathlib.Mathlib.Algebra.Group.Submonoid.Membership
import WellDefinedMathlib.Mathlib.Data.Finset.Lattice.Fold
import WellDefinedMathlib.Mathlib.Data.Finset.Prod
import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedMathlib.Mathlib.GroupTheory.Subgroup.Center
import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.CoveringSystem`

Mirror of `FormalConjecturesForMathlib.NumberTheory.CoveringSystem` (see `Archive/scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.CoveringSystem`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def CoveringSystem.coset.{u_1} {R : Type u_1} [CommSemiring R] (c : CoveringSystem R)
--|    (i : c.ι) : Set R
-- total

/-! ## Tags of operations not declared in this module -/
