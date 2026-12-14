module

public import Mathlib.RingTheory.Multiplicity
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.Data.ENat.Basic
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.RingTheory.Multiplicity`

The tags that can first be stated in `Mathlib.RingTheory.Multiplicity` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def multiplicity.{u_1} {α : Type u_1} [Monoid α] (a b : α) : ℕ
--|   A `ℕ`-valued version of `emultiplicity`, returning `0` instead of `⊤`.
-- Questionable: the docstring documents `0` instead of `⊤` for infinite multiplicity
-- (as `ENat.toNat`), e.g. `multiplicity a 0 = 0`.
declare_well_defined {α : Type*} [Monoid α] (a b : α) :
  multiplicity a b if FiniteMultiplicity a b by
  · exact finiteMultiplicity_iff_emultiplicity_ne_top.1 h_wd

/-! ## Tags of operations not declared in this module -/
