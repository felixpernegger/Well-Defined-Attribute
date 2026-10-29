module

public import Mathlib.GroupTheory.Subgroup.Center
import all Mathlib.GroupTheory.Subgroup.Center
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Well-definedness tags for `Mathlib.GroupTheory.Subgroup.Center`

Mirror of `Mathlib.GroupTheory.Subgroup.Center` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.GroupTheory.Subgroup.Center`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Subgroup.center.{u_1} (G : Type u_1) [Group G] : Subgroup G
--|   The center of a group `G` is the set of elements that commute with everything in `G`
-- total

--| def AddSubgroup.center.{u_1} (G : Type u_1) [AddGroup G] : AddSubgroup G
--|   The center of an additive group `G` is the set of elements that commute with everything in `G`
-- total

--| def Subgroup.centerCongr.{u_1, u_2} {G : Type u_1} {H : Type u_2} [Group G] [Group H]
--|    (e : G ≃* H) : ↥(Subgroup.center G) ≃* ↥(Subgroup.center H)
--|   The center of isomorphic groups are isomorphic.
-- total

--| def AddSubgroup.centerCongr.{u_1, u_2} {G : Type u_1} {H : Type u_2} [AddGroup G]
--|    [AddGroup H] (e : G ≃+ H) : ↥(AddSubgroup.center G) ≃+ ↥(AddSubgroup.center H)
--|   The center of isomorphic additive groups are isomorphic.
-- total

--| def Subgroup.centerToMulOpposite.{u_1} (G : Type u_1) [Group G] :
--|    ↥(Subgroup.center G) ≃* ↥(Subgroup.center Gᵐᵒᵖ)
--|   The center of a group is isomorphic to the center of its opposite.
-- total

--| def AddSubgroup.centerToAddOpposite.{u_1} (G : Type u_1) [AddGroup G] :
--|    ↥(AddSubgroup.center G) ≃+ ↥(AddSubgroup.center Gᵃᵒᵖ)
--|   The center of an additive group is isomorphic to the center of its opposite.
-- total

--| def Group.commGroupOfCenterEqTop.{u_1} {G : Type u_1} [Group G]
--|    (h : Subgroup.center G = ⊤) : CommGroup G
--|   A group is commutative if the center is the whole group.
-- The proof argument `center G = ⊤` guards it.
-- total

--| def AddGroup.addCommGroupOfCenterEqTop.{u_1} {G : Type u_1} [AddGroup G]
--|    (h : AddSubgroup.center G = ⊤) : AddCommGroup G
--|   An additive group is commutative if the center is the whole group.
-- The proof argument `center G = ⊤` guards it.
-- total

/-! ## Tags of operations not declared in this module -/
