module

public import Mathlib.RingTheory.Multiplicity
import all Mathlib.RingTheory.Multiplicity
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
public import WellDefinedMathlib.Mathlib.Data.ENat.Basic
public import WellDefinedMathlib.Mathlib.Data.Finset.Prod
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.RingTheory.Multiplicity`

Mirror of `Mathlib.RingTheory.Multiplicity` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.RingTheory.Multiplicity`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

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
declare_well_defined {α : Type*} [Monoid α] (a b : α) :
  multiplicity a b if FiniteMultiplicity a b by
  · exact finiteMultiplicity_iff_emultiplicity_ne_top.1 h_wd

/-! ## Tags of operations not declared in this module -/
