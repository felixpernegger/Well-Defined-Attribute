module

public import Mathlib.SetTheory.Cardinal.Cofinality.Basic
import all Mathlib.SetTheory.Cardinal.Cofinality.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
public import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
public import WellDefinedMathlib.Mathlib.Data.Finset.Prod
public import WellDefinedMathlib.Mathlib.Data.Fintype.Card
public import WellDefinedMathlib.Mathlib.Data.Nat.Bits
public import WellDefinedMathlib.Mathlib.Data.PNat.Notation
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Defs

/-!
# Well-definedness tags for `Mathlib.SetTheory.Cardinal.Cofinality.Basic`

Mirror of `Mathlib.SetTheory.Cardinal.Cofinality.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.SetTheory.Cardinal.Cofinality.Basic`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Order.cof.{u} (α : Type u) [Preorder α] : Cardinal.{u}
--|   The cofinality of a preorder is the smallest cardinality of a cofinal subset.
-- An infimum over a nonempty family (`univ` is cofinal); `cof α = 0` iff `α` is empty is honest.
-- total

/-! ## Tags of operations not declared in this module -/
