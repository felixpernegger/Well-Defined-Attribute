import Mathlib.SetTheory.Cardinal.Cofinality.Basic
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedOldMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic
import WellDefinedOldMathlib.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedOldMathlib.Mathlib.Data.Finset.Powerset
import WellDefinedOldMathlib.Mathlib.Data.Finset.Prod
import WellDefinedOldMathlib.Mathlib.Data.Fintype.Card
import WellDefinedOldMathlib.Mathlib.Data.Nat.Bits
import WellDefinedOldMathlib.Mathlib.Data.PNat.Notation
import WellDefinedOldMathlib.Mathlib.Order.SuccPred.Basic
import WellDefinedOldMathlib.Mathlib.SetTheory.Cardinal.Defs

/-!
# Well-definedness tags for `Mathlib.SetTheory.Cardinal.Cofinality.Basic`

Mirror of `Mathlib.SetTheory.Cardinal.Cofinality.Basic` (see `Archive/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.SetTheory.Cardinal.Cofinality.Basic`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Order.cof.{u} (α : Type u) [Preorder α] : Cardinal.{u}
--|   The cofinality of a preorder is the smallest cardinality of a cofinal subset.
-- An infimum over a nonempty family (`univ` is cofinal); `cof α = 0` iff `α` is empty is honest.
-- total

/-! ## Tags of operations not declared in this module -/
