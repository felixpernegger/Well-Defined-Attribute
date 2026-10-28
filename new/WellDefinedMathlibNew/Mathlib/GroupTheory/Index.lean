import Mathlib.GroupTheory.Index
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Submonoid.Membership
import WellDefinedMathlibNew.Mathlib.Algebra.Notation.Indicator
import WellDefinedMathlibNew.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedMathlibNew.Mathlib.Data.Set.Card
import WellDefinedMathlibNew.Mathlib.Dynamics.PeriodicPts.Defs
import WellDefinedMathlibNew.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlibNew.Mathlib.GroupTheory.Subgroup.Center
import WellDefinedMathlibNew.Mathlib.Order.OrderIsoNat

/-!
# Well-definedness tags for `Mathlib.GroupTheory.Index`

Mirror of `Mathlib.GroupTheory.Index` (see `new/scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.GroupTheory.Index`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Subgroup.index.{u_1} {G : Type u_1} [Group G] (H : Subgroup G) : ℕ
--|   The index of a subgroup as a natural number. Returns `0` if the index is infinite.
--|
--|   [Wikidata Q1464168](https://www.wikidata.org/wiki/Q1464168)
-- Questionable: the docstring documents `0` for infinite index, the `Nat.card`
-- convention.
declare_well_defined trusted {G : Type*} [Group G] (H : Subgroup G) :
  Subgroup.index H if H.FiniteIndex

--| def AddSubgroup.index.{u_1} {G : Type u_1} [AddGroup G] (H : AddSubgroup G) : ℕ
--|   The index of an additive subgroup as a natural number. Returns 0 if the index is infinite.
--|
--|   [Wikidata Q1464168](https://www.wikidata.org/wiki/Q1464168)
-- Questionable: the docstring documents `0` for infinite index, the `Nat.card`
-- convention.
declare_well_defined trusted {G : Type*} [AddGroup G] (H : AddSubgroup G) :
  AddSubgroup.index H if H.FiniteIndex

--| def Subgroup.relIndex.{u_1} {G : Type u_1} [Group G] (H K : Subgroup G) : ℕ
--|   If `H` and `K` are subgroups of a group `G`, then `relIndex H K : ℕ` is the index of `H ∩ K`
--|   in `K`. The function returns `0` if the index is infinite.
-- Questionable: the docstring documents `0` for infinite relative index, the
-- `Nat.card` convention.
declare_well_defined trusted {G : Type*} [Group G] (H K : Subgroup G) :
  Subgroup.relIndex H K if H.IsFiniteRelIndex K

--| def AddSubgroup.relIndex.{u_1} {G : Type u_1} [AddGroup G] (H K : AddSubgroup G) : ℕ
--|   If `H` and `K` are subgroups of an additive group `G`, then `relIndex H K : ℕ` is the index of
--|   `H ∩ K` in `K`. The function returns `0` if the index is infinite.
-- Questionable: the docstring documents `0` for infinite relative index, the
-- `Nat.card` convention.
declare_well_defined trusted {G : Type*} [AddGroup G] (H K : AddSubgroup G) :
  AddSubgroup.relIndex H K if H.IsFiniteRelIndex K

--| def Subgroup.fintypeOfIndexNeZero.{u_1} {G : Type u_1} [Group G] {H : Subgroup G}
--|    (hH : H.index ≠ 0) : Fintype (G ⧸ H)
--|   Finite index implies finite quotient.
-- The proof argument `H.index ≠ 0` guards it.
-- total

--| def AddSubgroup.fintypeOfIndexNeZero.{u_1} {G : Type u_1} [AddGroup G] {H : AddSubgroup G}
--|    (hH : H.index ≠ 0) : Fintype (G ⧸ H)
--|   Finite index implies finite quotient.
-- The proof argument `H.index ≠ 0` guards it.
-- total

--| def Subgroup.fintypeQuotientOfFiniteIndex.{u_1} {G : Type u_1} [Group G] {H : Subgroup G}
--|    [H.FiniteIndex] : Fintype (G ⧸ H)
--|   A finite index subgroup has finite quotient.
-- total

--| def AddSubgroup.fintypeQuotientOfFiniteIndex.{u_1} {G : Type u_1} [AddGroup G]
--|    {H : AddSubgroup G} [H.FiniteIndex] : Fintype (G ⧸ H)
--|   A finite index subgroup has finite quotient
-- total

/-! ## Tags of operations not declared in this module -/
