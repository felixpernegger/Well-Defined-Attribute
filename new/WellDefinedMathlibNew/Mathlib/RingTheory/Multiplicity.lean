import Mathlib.RingTheory.Multiplicity
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlibNew.Mathlib.Algebra.GroupWithZero.WithZero
import WellDefinedMathlibNew.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedMathlibNew.Mathlib.Data.ENat.Basic
import WellDefinedMathlibNew.Mathlib.Data.Finset.Prod
import WellDefinedMathlibNew.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.RingTheory.Multiplicity`

Mirror of `Mathlib.RingTheory.Multiplicity` (see `new/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.RingTheory.Multiplicity`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| abbrev FiniteMultiplicity.{u_1} {α : Type u_1} [Monoid α] (a b : α) : Prop
--|   `FiniteMultiplicity a b` indicates that the multiplicity of `a` in `b` is finite.
-- total

--| def emultiplicity.{u_1} {α : Type u_1} [Monoid α] (a b : α) : ℕ∞
--|   `emultiplicity a b` returns the largest natural number `n` such that `a ^ n ∣ b`, as an `ℕ∞`.
--|   If `∀ n, a ^ n ∣ b` then it returns `⊤`.
-- `⊤` if all powers divide (e.g. `b = 0` or `a` a unit) is the honest value in `ℕ∞`.
-- total

--| def multiplicity.{u_1} {α : Type u_1} [Monoid α] (a b : α) : ℕ
--|   A `ℕ`-valued version of `emultiplicity`, returning `0` instead of `⊤`.
-- Questionable: the docstring documents `0` instead of `⊤` for infinite multiplicity
-- (as `ENat.toNat`), e.g. `multiplicity a 0 = 0`.
declare_well_defined trusted {α : Type*} [Monoid α] (a b : α) :
  multiplicity a b if FiniteMultiplicity a b

/-! ## Tags of operations not declared in this module -/
