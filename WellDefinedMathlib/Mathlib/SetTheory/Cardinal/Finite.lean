module

public import Mathlib.SetTheory.Cardinal.Finite
import all Mathlib.SetTheory.Cardinal.Finite
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.Algebra.Order.Group.Unbundled.Abs
public import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
public import WellDefinedMathlib.Mathlib.Data.ENat.Basic
public import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
public import WellDefinedMathlib.Mathlib.Data.Finset.Prod
public import WellDefinedMathlib.Mathlib.Data.Fintype.Card
public import WellDefinedMathlib.Mathlib.Data.Nat.Bits
public import WellDefinedMathlib.Mathlib.Data.PNat.Notation
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Defs

/-!
# Well-definedness tags for `Mathlib.SetTheory.Cardinal.Finite`

Mirror of `Mathlib.SetTheory.Cardinal.Finite` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.SetTheory.Cardinal.Finite`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.card.{u_3} (α : Type u_3) : ℕ
--|   `Nat.card α` is the cardinality of `α` as a natural number. If `α` is infinite, `Nat.card α =
--|   0`.
-- The docstring says `Nat.card α = 0` for infinite `α`, but this is a junk value.
declare_well_defined (α : Type*) : Nat.card α if Finite α

--| def Nat.equivFinOfCardPos.{u_3} {α : Type u_3} (h : Nat.card α ≠ 0) : α ≃ Fin (Nat.card α)
--|   If the cardinality is positive, that means it is a finite type, so there is an equivalence
--|   between `α` and `Fin (Nat.card α)`. See also `Finite.equivFin`.
-- total

--| def ENat.card.{u_3} (α : Type u_3) : ℕ∞
--|   `ENat.card α` is the cardinality of `α` as an extended natural number. If `α` is infinite,
--|   `ENat.card α = ⊤`.
-- total

/-! ## Tags of operations not declared in this module -/
