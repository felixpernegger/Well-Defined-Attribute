import Mathlib.SetTheory.Cardinal.Cofinality.Basic
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlibNew.Mathlib.Algebra.GroupWithZero.Units.Basic
import WellDefinedMathlibNew.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedMathlibNew.Mathlib.Data.Finset.Powerset
import WellDefinedMathlibNew.Mathlib.Data.Finset.Prod
import WellDefinedMathlibNew.Mathlib.Data.Fintype.Card
import WellDefinedMathlibNew.Mathlib.Data.Nat.Bits
import WellDefinedMathlibNew.Mathlib.Data.PNat.Notation
import WellDefinedMathlibNew.Mathlib.Order.SuccPred.Basic
import WellDefinedMathlibNew.Mathlib.SetTheory.Cardinal.Defs

/-!
# Well-definedness tags for `Mathlib.SetTheory.Cardinal.Cofinality.Basic`

Mirror of `Mathlib.SetTheory.Cardinal.Cofinality.Basic` (see `old/scripts/mirror.py`). The imports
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
