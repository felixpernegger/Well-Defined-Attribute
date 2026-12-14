module

public import Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Order.SuccPred.Basic`

The tags that can first be stated in `Mathlib.Order.SuccPred.Basic` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Order.succ.{u_1} {α : Type u_1} [Preorder α] [SuccOrder α] : α → α
--|   The successor of an element. If `a` is not maximal, then `succ a` is the least element greater
--|   than `a`. If `a` is maximal, then `succ a = a`.
-- Questionable: the docstring documents `succ a = a` for maximal `a` (e.g. `Fin.last`), a
-- clamp where no successor exists. Honest in `ℕ∞` (`⊤ + 1 = ⊤`), meaningless in `Fin n`.
declare_well_defined {α : Type*} [Preorder α] [SuccOrder α] (a : α) : Order.succ a if ¬IsMax a

--| def Order.pred.{u_1} {α : Type u_1} [Preorder α] [PredOrder α] : α → α
--|   The predecessor of an element. If `a` is not minimal, then `pred a` is the greatest element
--|   less than `a`. If `a` is minimal, then `pred a = a`.
-- Questionable: the docstring documents `pred a = a` for minimal `a` (e.g. `pred 0 = 0` in
-- `ℕ`), a clamp where no predecessor exists.
declare_well_defined {α : Type*} [Preorder α] [PredOrder α] (a : α) : Order.pred a if ¬IsMin a

/-! ## Tags of operations not declared in this module -/
