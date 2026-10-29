module

public import Mathlib.GroupTheory.Nilpotent
import all Mathlib.GroupTheory.Nilpotent
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import WellDefinedMathlib.Mathlib.Algebra.Order.Round
public import WellDefinedMathlib.Mathlib.Data.Finset.Sym
public import WellDefinedMathlib.Mathlib.Data.Nat.Totient
public import WellDefinedMathlib.Mathlib.GroupTheory.Exponent
public import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
public import WellDefinedMathlib.Mathlib.GroupTheory.Perm.Sign
public import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Maps

/-!
# Well-definedness tags for `Mathlib.GroupTheory.Nilpotent`

Mirror of `Mathlib.GroupTheory.Nilpotent` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.GroupTheory.Nilpotent`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Subgroup.upperCentralSeriesStep.{u_1} {G : Type u_1} [Group G] (N : Subgroup G)
--|    [N.Normal] : Subgroup G
--|   If `N` is a normal subgroup of `G`, then the set `{x : G | ∀ y : G, x*y*x⁻¹*y⁻¹ ∈ N}` is a
--|   subgroup of `G` (because it is the preimage in `G` of the centre of the quotient group `G/N`.)
-- total

--| def AddSubgroup.upperCentralSeriesStep.{u_1} {G : Type u_1} [AddGroup G]
--|    (N : AddSubgroup G) [N.Normal] : AddSubgroup G
--|   If `N` is a normal additive subgroup of `G`, then the set `{x : G | ∀ y : G, x + y -x - y ∈
--|   N}` is an additive subgroup of `G` (because it is the preimage in `G` of the centre of the
--|   additive quotient group `G/N`.)
-- total

--| def Subgroup.upperCentralSeriesAux.{u_1} (G : Type u_1) [Group G] :
--|    ℕ → (H : Subgroup G) ×' H.Characteristic
--|   An auxiliary type-theoretic definition defining both the upper central series of a group, and
--|   a proof that it is characteristic, all in one go.
-- skip: implementation detail of `Subgroup.upperCentralSeries`

--| def AddSubgroup.upperCentralSeriesAux.{u_2} (G : Type u_2) [AddGroup G] :
--|    ℕ → (H : AddSubgroup G) ×' H.Characteristic
--|   An auxiliary type-theoretic definition defining both the upper central series of an additive
--|   group, and a proof that it is characteristic, all in one go.
-- skip: implementation detail of `AddSubgroup.upperCentralSeries`

--| def Subgroup.upperCentralSeries.{u_1} (G : Type u_1) [Group G] (n : ℕ) : Subgroup G
--|   `upperCentralSeries G n` is the `n`th term in the upper central series of `G`.
--|
--|   This is the increasing chain of subgroups of `G` that starts with the trivial subgroup `⊥` of
--|   `G` and then continues defining `upperCentralSeries G (n + 1)` to be all the elements of `G`
--|   that, modulo `upperCentralSeries G n`, belong to the center of the quotient `G ⧸
--|   upperCentralSeries G n`.
--|
--|   …
-- total

--| def AddSubgroup.upperCentralSeries.{u_1} (G : Type u_1) [AddGroup G] (n : ℕ) :
--|    AddSubgroup G
--|   `upperCentralSeries G n` is the `n`th term in the upper central series of `G`.
--|
--|   This is the increasing chain of additive subgroups of `G` that starts with the trivial
--|   additive subgroup `⊥` of `G` and then continues defining `upperCentralSeries G (n + 1)` to be
--|   all the elements of `G` that, modulo `upperCentralSeries G n`, belong to the center of the
--|   additive quotient `G ⧸ upperCentralSeries G n`.
--|
--|   …
-- total

--| def Group.IsVirtuallyNilpotent.{u_1} (G : Type u_1) [Group G] : Prop
--|   A group `G` is virtually nilpotent if it has a nilpotent cofinite subgroup `N`.
-- total

--| def AddGroup.IsVirtuallyNilpotent.{u_1} (G : Type u_1) [AddGroup G] : Prop
--|   An additive group `G` is virtually nilpotent if it has a nilpotent cofinite additive subgroup
--|   `N`.
-- total

--| def Subgroup.IsAscendingCentralSeries.{u_1} {G : Type u_1} [Group G]
--|    (H : ℕ → Subgroup G) : Prop
--|   A sequence of subgroups of `G` is an ascending central series if `H 0` is trivial and `⁅H (n +
--|   1), G⁆ ⊆ H n` for all `n`. Note that we do not require that `H n = G` for some `n`.
-- total

--| def AddSubgroup.IsAscendingCentralSeries.{u_1} {G : Type u_1} [AddGroup G]
--|    (H : ℕ → AddSubgroup G) : Prop
--|   A sequence of additive subgroups of `G` is an ascending central series if `H 0` is trivial and
--|   `⁅H (n + 1), G⁆ ⊆ H n` for all `n`. We do not require that `H n = G` for some `n`.
-- total

--| def Subgroup.IsDescendingCentralSeries.{u_1} {G : Type u_1} [Group G]
--|    (H : ℕ → Subgroup G) : Prop
--|   A sequence of subgroups of `G` is a descending central series if `H 0` is `G` and `⁅H n, G⁆ ⊆
--|   H (n + 1)` for all `n`. Note that we do not require that `H n = {1}` for some `n`.
-- total

--| def AddSubgroup.IsDescendingCentralSeries.{u_1} {G : Type u_1} [AddGroup G]
--|    (H : ℕ → AddSubgroup G) : Prop
--|   A sequence of additive subgroups of `G` is a descending central series if `H 0` is `G` and `⁅H
--|   n, G⁆ ⊆ H (n + 1)` for all `n`. We do not require that `H n = {1}` for some `n`.
-- total

--| def Subgroup.lowerCentralSeries.{u_1} {G : Type u_1} [Group G] (S : Subgroup G) :
--|    ℕ → Subgroup G
--|   The lower central series of a subgroup `S` of `G`, computed in the ambient group `G`. This is
--|   the iterated commutator `⁅⁅⋯⁅S, S⁆, S⁆⋯, S⁆`, a subgroup of `G`. The lower central series of
--|   `G` itself is the case `S = ⊤`.
-- total

--| def AddSubgroup.lowerCentralSeries.{u_2} {G : Type u_2} [AddGroup G] (S : AddSubgroup G) :
--|    ℕ → AddSubgroup G
--|   The lower central series of an additive subgroup `S` of `G`, computed in the ambient additive
--|   group `G`.
-- total

--| def Group.nilpotencyClass.{u_1} (G : Type u_1) [Group G] : ℕ
--|   The nilpotency class of a nilpotent group is the smallest natural `n` such that the `n`-th
--|   term of the upper central series is `G`. If `G` is not nilpotent then the nilpotency class
--|   takes the junk value 0.
declare_well_defined (G : Type*) [Group G] : Group.nilpotencyClass G if Group.IsNilpotent G

--| def AddGroup.nilpotencyClass.{u_1} (G : Type u_1) [AddGroup G] : ℕ
--|   The nilpotency class of a nilpotent additive group is the smallest natural `n` such that the
--|   `n`-th term of the upper central series is `G`. If `G` is not nilpotent then the nilpotency
--|   class takes the junk value 0.
declare_well_defined (G : Type*) [AddGroup G] : AddGroup.nilpotencyClass G if AddGroup.IsNilpotent G

--| def commGroupOfNilpotencyClass.{u_1} {G : Type u_1} [Group G] [Group.IsNilpotent G]
--|    (h : Group.nilpotencyClass G ≤ 1) : CommGroup G
--|   Groups with nilpotency class at most one are abelian.
-- total

--| def addCommGroupOfNilpotencyClass.{u_1} {G : Type u_1} [AddGroup G]
--|    [AddGroup.IsNilpotent G] (h : AddGroup.nilpotencyClass G ≤ 1) : AddCommGroup G
--|   Additive groups with nilpotency class at most one are abelian.
-- total

--| instance instCommGroupOfIsSimpleGroupOfIsNilpotent.{u_1} {G : Type u_1} [Group G]
--|    [IsSimpleGroup G] [Group.IsNilpotent G] : CommGroup G

--| instance instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent.{u_1} {G : Type u_1} [AddGroup G]
--|    [IsSimpleAddGroup G] [AddGroup.IsNilpotent G] : AddCommGroup G

--| def upperCentralSeriesStep.{u_1} {G : Type u_1} [Group G] (N : Subgroup G) [N.Normal] :
--|    Subgroup G
--|   **Alias** of `Subgroup.upperCentralSeriesStep`.
--|
--|   ---
--|
--|   If `N` is a normal subgroup of `G`, then the set `{x : G | ∀ y : G, x*y*x⁻¹*y⁻¹ ∈ N}` is a
--|   subgroup of `G` (because it is the preimage in `G` of the centre of the quotient group `G/N`.)
-- skip: deprecated alias of `Subgroup.upperCentralSeriesStep`

--| def upperCentralSeriesAux.{u_1} (G : Type u_1) [Group G] :
--|    ℕ → (H : Subgroup G) ×' H.Characteristic
--|   **Alias** of `Subgroup.upperCentralSeriesAux`.
--|
--|   ---
--|
--|   An auxiliary type-theoretic definition defining both the upper central series of a group, and
--|   a proof that it is characteristic, all in one go.
-- skip: deprecated alias of `Subgroup.upperCentralSeriesAux`

--| def upperCentralSeries.{u_1} (G : Type u_1) [Group G] (n : ℕ) : Subgroup G
--|   **Alias** of `Subgroup.upperCentralSeries`.
--|
--|   ---
--|
--|   `upperCentralSeries G n` is the `n`th term in the upper central series of `G`.
--|
--|   This is the increasing chain of subgroups of `G` that starts with the trivial subgroup `⊥` of
--|   …
-- skip: deprecated alias of `Subgroup.upperCentralSeries`

--| def IsAscendingCentralSeries.{u_1} {G : Type u_1} [Group G] (H : ℕ → Subgroup G) : Prop
--|   **Alias** of `Subgroup.IsAscendingCentralSeries`.
--|
--|   ---
--|
--|   A sequence of subgroups of `G` is an ascending central series if `H 0` is trivial and `⁅H (n +
--|   1), G⁆ ⊆ H n` for all `n`. Note that we do not require that `H n = G` for some `n`.
-- skip: deprecated alias of `Subgroup.IsAscendingCentralSeries`

--| def IsDescendingCentralSeries.{u_1} {G : Type u_1} [Group G] (H : ℕ → Subgroup G) : Prop
--|   **Alias** of `Subgroup.IsDescendingCentralSeries`.
--|
--|   ---
--|
--|   A sequence of subgroups of `G` is a descending central series if `H 0` is `G` and `⁅H n, G⁆ ⊆
--|   H (n + 1)` for all `n`. Note that we do not require that `H n = {1}` for some `n`.
-- skip: deprecated alias of `Subgroup.IsDescendingCentralSeries`

--| def lowerCentralSeries.{u_1} {G : Type u_1} [Group G] (S : Subgroup G) : ℕ → Subgroup G
--|   **Alias** of `Subgroup.lowerCentralSeries`.
--|
--|   ---
--|
--|   The lower central series of a subgroup `S` of `G`, computed in the ambient group `G`. This is
--|   the iterated commutator `⁅⁅⋯⁅S, S⁆, S⁆⋯, S⁆`, a subgroup of `G`. The lower central series of
--|   `G` itself is the case `S = ⊤`.
-- skip: deprecated alias of `Subgroup.lowerCentralSeries`

/-! ## Tags of operations not declared in this module -/
