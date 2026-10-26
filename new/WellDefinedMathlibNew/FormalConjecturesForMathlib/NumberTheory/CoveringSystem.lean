import FormalConjecturesForMathlib.NumberTheory.CoveringSystem
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlibNew.Mathlib.Algebra.Field.Defs
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Pointwise.Set.Basic
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Pointwise.Set.Scalar
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Submonoid.Membership
import WellDefinedMathlibNew.Mathlib.Data.Finset.Lattice.Fold
import WellDefinedMathlibNew.Mathlib.Data.Finset.Prod
import WellDefinedMathlibNew.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedMathlibNew.Mathlib.GroupTheory.Subgroup.Center
import WellDefinedMathlibNew.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.CoveringSystem`

Mirror of `FormalConjecturesForMathlib.NumberTheory.CoveringSystem` (see `old/scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.CoveringSystem`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def CoveringSystem.coset.{u_1} {R : Type u_1} [CommSemiring R] (c : CoveringSystem R)
--|    (i : c.ι) : Set R
-- total

/-! ## Tags of operations not declared in this module -/
