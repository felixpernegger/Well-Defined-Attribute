module

public import Mathlib.GroupTheory.Index
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Set.Card
public import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat

/-!
# Well-definedness tags for `Mathlib.GroupTheory.Index`

The tags that can first be stated in `Mathlib.GroupTheory.Index` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Subgroup.index.{u_1} {G : Type u_1} [Group G] (H : Subgroup G) : ℕ
--|   The index of a subgroup as a natural number. Returns `0` if the index is infinite.
--|
--|   [Wikidata Q1464168](https://www.wikidata.org/wiki/Q1464168)
-- Questionable: the docstring documents `0` for infinite index, the `Nat.card`
-- convention.
declare_well_defined {G : Type*} [Group G] (H : Subgroup G) :
  Subgroup.index H if H.FiniteIndex by
  · exact H.finite_quotient_of_finiteIndex

--| def AddSubgroup.index.{u_1} {G : Type u_1} [AddGroup G] (H : AddSubgroup G) : ℕ
--|   The index of an additive subgroup as a natural number. Returns 0 if the index is infinite.
--|
--|   [Wikidata Q1464168](https://www.wikidata.org/wiki/Q1464168)
-- Questionable: the docstring documents `0` for infinite index, the `Nat.card`
-- convention.
declare_well_defined {G : Type*} [AddGroup G] (H : AddSubgroup G) :
  AddSubgroup.index H if H.FiniteIndex by
  · exact H.finite_quotient_of_finiteIndex

--| def Subgroup.relIndex.{u_1} {G : Type u_1} [Group G] (H K : Subgroup G) : ℕ
--|   If `H` and `K` are subgroups of a group `G`, then `relIndex H K : ℕ` is the index of `H ∩ K`
--|   in `K`. The function returns `0` if the index is infinite.
-- Questionable: the docstring documents `0` for infinite relative index, the
-- `Nat.card` convention.
declare_well_defined {G : Type*} [Group G] (H K : Subgroup G) :
  Subgroup.relIndex H K if H.IsFiniteRelIndex K by
  · exact ⟨h_wd.relIndex_ne_zero⟩

--| def AddSubgroup.relIndex.{u_1} {G : Type u_1} [AddGroup G] (H K : AddSubgroup G) : ℕ
--|   If `H` and `K` are subgroups of an additive group `G`, then `relIndex H K : ℕ` is the index of
--|   `H ∩ K` in `K`. The function returns `0` if the index is infinite.
-- Questionable: the docstring documents `0` for infinite relative index, the
-- `Nat.card` convention.
declare_well_defined {G : Type*} [AddGroup G] (H K : AddSubgroup G) :
  AddSubgroup.relIndex H K if H.IsFiniteRelIndex K by
  · exact ⟨h_wd.relIndex_ne_zero⟩

/-! ## Tags of operations not declared in this module -/
