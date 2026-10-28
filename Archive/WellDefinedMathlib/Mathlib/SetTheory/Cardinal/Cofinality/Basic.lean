import Mathlib.SetTheory.Cardinal.Cofinality.Basic
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic
import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
import WellDefinedMathlib.Mathlib.Data.Finset.Prod
import WellDefinedMathlib.Mathlib.Data.Fintype.Card
import WellDefinedMathlib.Mathlib.Data.Nat.Bits
import WellDefinedMathlib.Mathlib.Data.PNat.Notation
import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Defs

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
