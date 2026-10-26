import Mathlib.SetTheory.Cardinal.Finite
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlibNew.Mathlib.Algebra.GroupWithZero.WithZero
import WellDefinedMathlibNew.Mathlib.Algebra.Order.Group.Unbundled.Abs
import WellDefinedMathlibNew.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedMathlibNew.Mathlib.Data.ENat.Basic
import WellDefinedMathlibNew.Mathlib.Data.Finset.Powerset
import WellDefinedMathlibNew.Mathlib.Data.Finset.Prod
import WellDefinedMathlibNew.Mathlib.Data.Fintype.Card
import WellDefinedMathlibNew.Mathlib.Data.Nat.Bits
import WellDefinedMathlibNew.Mathlib.Data.PNat.Notation
import WellDefinedMathlibNew.Mathlib.Order.SuccPred.Basic
import WellDefinedMathlibNew.Mathlib.SetTheory.Cardinal.Defs

/-!
# Well-definedness tags for `Mathlib.SetTheory.Cardinal.Finite`

Mirror of `Mathlib.SetTheory.Cardinal.Finite` (see `old/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.SetTheory.Cardinal.Finite`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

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
