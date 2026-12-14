module

public import Mathlib.SetTheory.Cardinal.Finite
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.Data.ENat.Basic
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.SetTheory.Cardinal.Finite`

The tags that can first be stated in `Mathlib.SetTheory.Cardinal.Finite` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Nat.card.{u_3} (α : Type u_3) : ℕ
--|   `Nat.card α` is the cardinality of `α` as a natural number. If `α` is infinite, `Nat.card α =
--|   0`.
-- The docstring says `Nat.card α = 0` for infinite `α`, but this is a junk value.
declare_well_defined (α : Type*) : Nat.card α if Finite α

/-! ## Tags of operations not declared in this module -/
