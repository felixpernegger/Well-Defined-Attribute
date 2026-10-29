module

public import Mathlib.Algebra.Group.Subgroup.Ker
import all Mathlib.Algebra.Group.Subgroup.Ker
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Well-definedness tags for `Mathlib.Algebra.Group.Subgroup.Ker`

Mirror of `Mathlib.Algebra.Group.Subgroup.Ker` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Algebra.Group.Subgroup.Ker`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MonoidHom.range.{u_1, u_4} {G : Type u_1} [Group G] {N : Type u_4} [Group N]
--|    (f : G →* N) : Subgroup N
--|   The range of a monoid homomorphism from a group is a subgroup.
-- total

--| def AddMonoidHom.range.{u_1, u_4} {G : Type u_1} [AddGroup G] {N : Type u_4} [AddGroup N]
--|    (f : G →+ N) : AddSubgroup N
--|   The range of an `AddMonoidHom` from an `AddGroup` is an `AddSubgroup`.
-- total

--| def MonoidHom.rangeRestrict.{u_1, u_4} {G : Type u_1} [Group G] {N : Type u_4} [Group N]
--|    (f : G →* N) : G →* ↥f.range
--|   The canonical surjective group homomorphism `G →* f(G)` induced by a group homomorphism `G →*
--|   N`.
-- total

--| def AddMonoidHom.rangeRestrict.{u_1, u_4} {G : Type u_1} [AddGroup G] {N : Type u_4}
--|    [AddGroup N] (f : G →+ N) : G →+ ↥f.range
--|   The canonical surjective `AddGroup` homomorphism `G →+ f(G)` induced by a group homomorphism
--|   `G →+ N`.
-- total

--| def MonoidHom.ofLeftInverse.{u_1, u_4} {G : Type u_1} [Group G] {N : Type u_4} [Group N]
--|    {f : G →* N} {g : N →* G} (h : Function.LeftInverse ⇑g ⇑f) : G ≃* ↥f.range
--|   Computable alternative to `MonoidHom.ofInjective`.
-- total

--| def AddMonoidHom.ofLeftInverse.{u_1, u_4} {G : Type u_1} [AddGroup G] {N : Type u_4}
--|    [AddGroup N] {f : G →+ N} {g : N →+ G} (h : Function.LeftInverse ⇑g ⇑f) :
--|    G ≃+ ↥f.range
--|   Computable alternative to `AddMonoidHom.ofInjective`.
-- total

--| def MonoidHom.ofInjective.{u_1, u_4} {G : Type u_1} [Group G] {N : Type u_4} [Group N]
--|    {f : G →* N} (hf : Function.Injective ⇑f) : G ≃* ↥f.range
--|   The range of an injective group homomorphism is isomorphic to its domain.
-- total

--| def AddMonoidHom.ofInjective.{u_1, u_4} {G : Type u_1} [AddGroup G] {N : Type u_4}
--|    [AddGroup N] {f : G →+ N} (hf : Function.Injective ⇑f) : G ≃+ ↥f.range
--|   The range of an injective additive group homomorphism is isomorphic to its domain.
-- total

--| def MonoidHom.ker.{u_1, u_6} {G : Type u_1} [Group G] {M : Type u_6} [MulOneClass M]
--|    (f : G →* M) : Subgroup G
--|   The multiplicative kernel of a monoid homomorphism is the subgroup of elements `x : G` such
--|   that `f x = 1`
-- total

--| def AddMonoidHom.ker.{u_1, u_6} {G : Type u_1} [AddGroup G] {M : Type u_6}
--|    [AddZeroClass M] (f : G →+ M) : AddSubgroup G
--|   The additive kernel of an `AddMonoid` homomorphism is the `AddSubgroup` of elements such that
--|   `f x = 0`
-- total

--| def MonoidHom.eqLocus.{u_1, u_6} {G : Type u_1} [Group G] {M : Type u_6} [Monoid M]
--|    (f g : G →* M) : Subgroup G
--|   The subgroup of elements `x : G` such that `f x = g x`
-- total

--| def AddMonoidHom.eqLocus.{u_1, u_6} {G : Type u_1} [AddGroup G] {M : Type u_6}
--|    [AddMonoid M] (f g : G →+ M) : AddSubgroup G
--|   The additive subgroup of elements `x : G` such that `f x = g x`
-- total

--| def Subgroup.MapSubtype.orderIso.{u_1} {G : Type u_1} [Group G] (H : Subgroup G) :
--|    Subgroup ↥H ≃o { H' // H' ≤ H }
--|   Subgroups of the subgroup `H` are considered as subgroups that are less than or equal to `H`.
-- total

--| def AddSubgroup.MapSubtype.orderIso.{u_1} {G : Type u_1} [AddGroup G]
--|    (H : AddSubgroup G) : AddSubgroup ↥H ≃o { H' // H' ≤ H }
--|   Additive subgroups of the subgroup `H` are considered as additive subgroups that are less than
--|   or equal to `H`.
-- total

/-! ## Tags of operations not declared in this module -/
