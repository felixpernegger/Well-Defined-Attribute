module

public import Mathlib.Algebra.Group.Prod
import all Mathlib.Algebra.Group.Prod
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Equiv.Defs

/-!
# Well-definedness tags for `Mathlib.Algebra.Group.Prod`

Mirror of `Mathlib.Algebra.Group.Prod` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Algebra.Group.Prod`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance Prod.instInvolutiveNeg.{u_3, u_4} {M : Type u_3} {N : Type u_4} [InvolutiveNeg M]
--|    [InvolutiveNeg N] : InvolutiveNeg (M × N)

--| instance Prod.instInvolutiveInv.{u_3, u_4} {M : Type u_3} {N : Type u_4} [InvolutiveInv M]
--|    [InvolutiveInv N] : InvolutiveInv (M × N)

--| instance Prod.addCommMagma.{u_3, u_4} {M : Type u_3} {N : Type u_4} [AddCommMagma M]
--|    [AddCommMagma N] : AddCommMagma (M × N)

--| instance Prod.commMagma.{u_3, u_4} {M : Type u_3} {N : Type u_4} [CommMagma M] [CommMagma N] :
--|    CommMagma (M × N)

--| instance Prod.instSemigroup.{u_3, u_4} {M : Type u_3} {N : Type u_4} [Semigroup M]
--|    [Semigroup N] : Semigroup (M × N)

--| instance Prod.instAddSemigroup.{u_3, u_4} {M : Type u_3} {N : Type u_4} [AddSemigroup M]
--|    [AddSemigroup N] : AddSemigroup (M × N)

--| instance Prod.instAddCommSemigroup.{u_1, u_2} {G : Type u_1} {H : Type u_2}
--|    [AddCommSemigroup G] [AddCommSemigroup H] : AddCommSemigroup (G × H)

--| instance Prod.instCommSemigroup.{u_1, u_2} {G : Type u_1} {H : Type u_2} [CommSemigroup G]
--|    [CommSemigroup H] : CommSemigroup (G × H)

--| instance Prod.instAddZeroClass.{u_3, u_4} {M : Type u_3} {N : Type u_4} [AddZeroClass M]
--|    [AddZeroClass N] : AddZeroClass (M × N)

--| instance Prod.instMulOneClass.{u_3, u_4} {M : Type u_3} {N : Type u_4} [MulOneClass M]
--|    [MulOneClass N] : MulOneClass (M × N)

--| instance Prod.instAddMonoid.{u_3, u_4} {M : Type u_3} {N : Type u_4} [AddMonoid M]
--|    [AddMonoid N] : AddMonoid (M × N)

--| instance Prod.instMonoid.{u_3, u_4} {M : Type u_3} {N : Type u_4} [Monoid M] [Monoid N] :
--|    Monoid (M × N)

--| instance Prod.instDivInvMonoid.{u_1, u_2} {G : Type u_1} {H : Type u_2} [DivInvMonoid G]
--|    [DivInvMonoid H] : DivInvMonoid (G × H)

--| instance Prod.subNegMonoid.{u_1, u_2} {G : Type u_1} {H : Type u_2} [SubNegMonoid G]
--|    [SubNegMonoid H] : SubNegMonoid (G × H)

--| instance Prod.instSubtractionMonoid.{u_1, u_2} {G : Type u_1} {H : Type u_2}
--|    [SubtractionMonoid G] [SubtractionMonoid H] : SubtractionMonoid (G × H)

--| instance Prod.instDivisionMonoid.{u_1, u_2} {G : Type u_1} {H : Type u_2} [DivisionMonoid G]
--|    [DivisionMonoid H] : DivisionMonoid (G × H)

--| instance Prod.SubtractionCommMonoid.{u_1, u_2} {G : Type u_1} {H : Type u_2}
--|    [SubtractionCommMonoid G] [SubtractionCommMonoid H] : SubtractionCommMonoid (G × H)

--| instance Prod.instDivisionCommMonoid.{u_1, u_2} {G : Type u_1} {H : Type u_2}
--|    [DivisionCommMonoid G] [DivisionCommMonoid H] : DivisionCommMonoid (G × H)

--| instance Prod.instGroup.{u_1, u_2} {G : Type u_1} {H : Type u_2} [Group G] [Group H] :
--|    Group (G × H)

--| instance Prod.instAddGroup.{u_1, u_2} {G : Type u_1} {H : Type u_2} [AddGroup G] [AddGroup H] :
--|    AddGroup (G × H)

--| instance Prod.instLeftCancelSemigroup.{u_1, u_2} {G : Type u_1} {H : Type u_2}
--|    [LeftCancelSemigroup G] [LeftCancelSemigroup H] : LeftCancelSemigroup (G × H)

--| instance Prod.instAddLeftCancelSemigroup.{u_1, u_2} {G : Type u_1} {H : Type u_2}
--|    [AddLeftCancelSemigroup G] [AddLeftCancelSemigroup H] :
--|    AddLeftCancelSemigroup (G × H)

--| instance Prod.instAddRightCancelSemigroup.{u_1, u_2} {G : Type u_1} {H : Type u_2}
--|    [AddRightCancelSemigroup G] [AddRightCancelSemigroup H] :
--|    AddRightCancelSemigroup (G × H)

--| instance Prod.instRightCancelSemigroup.{u_1, u_2} {G : Type u_1} {H : Type u_2}
--|    [RightCancelSemigroup G] [RightCancelSemigroup H] : RightCancelSemigroup (G × H)

--| instance Prod.instAddLeftCancelMonoid.{u_3, u_4} {M : Type u_3} {N : Type u_4}
--|    [AddLeftCancelMonoid M] [AddLeftCancelMonoid N] : AddLeftCancelMonoid (M × N)

--| instance Prod.instLeftCancelMonoid.{u_3, u_4} {M : Type u_3} {N : Type u_4}
--|    [LeftCancelMonoid M] [LeftCancelMonoid N] : LeftCancelMonoid (M × N)

--| instance Prod.instAddRightCancelMonoid.{u_3, u_4} {M : Type u_3} {N : Type u_4}
--|    [AddRightCancelMonoid M] [AddRightCancelMonoid N] : AddRightCancelMonoid (M × N)

--| instance Prod.instRightCancelMonoid.{u_3, u_4} {M : Type u_3} {N : Type u_4}
--|    [RightCancelMonoid M] [RightCancelMonoid N] : RightCancelMonoid (M × N)

--| instance Prod.instAddCancelMonoid.{u_3, u_4} {M : Type u_3} {N : Type u_4} [AddCancelMonoid M]
--|    [AddCancelMonoid N] : AddCancelMonoid (M × N)

--| instance Prod.instCancelMonoid.{u_3, u_4} {M : Type u_3} {N : Type u_4} [CancelMonoid M]
--|    [CancelMonoid N] : CancelMonoid (M × N)

--| instance Prod.instCommMonoid.{u_3, u_4} {M : Type u_3} {N : Type u_4} [CommMonoid M]
--|    [CommMonoid N] : CommMonoid (M × N)

--| instance Prod.instAddCommMonoid.{u_3, u_4} {M : Type u_3} {N : Type u_4} [AddCommMonoid M]
--|    [AddCommMonoid N] : AddCommMonoid (M × N)

--| instance Prod.instAddCancelCommMonoid.{u_3, u_4} {M : Type u_3} {N : Type u_4}
--|    [AddCancelCommMonoid M] [AddCancelCommMonoid N] : AddCancelCommMonoid (M × N)

--| instance Prod.instCancelCommMonoid.{u_3, u_4} {M : Type u_3} {N : Type u_4}
--|    [CancelCommMonoid M] [CancelCommMonoid N] : CancelCommMonoid (M × N)

--| instance Prod.instAddCommGroup.{u_1, u_2} {G : Type u_1} {H : Type u_2} [AddCommGroup G]
--|    [AddCommGroup H] : AddCommGroup (G × H)

--| instance Prod.instCommGroup.{u_1, u_2} {G : Type u_1} {H : Type u_2} [CommGroup G]
--|    [CommGroup H] : CommGroup (G × H)

--| def MulHom.fst.{u_3, u_4} (M : Type u_3) (N : Type u_4) [Mul M] [Mul N] : M × N →ₙ* M
--|   Given magmas `M`, `N`, the natural projection homomorphism from `M × N` to `M`.
-- total

--| def AddHom.fst.{u_3, u_4} (M : Type u_3) (N : Type u_4) [Add M] [Add N] : M × N →ₙ+ M
--|   Given additive magmas `A`, `B`, the natural projection homomorphism from `A × B` to `A`
-- total

--| def MulHom.snd.{u_3, u_4} (M : Type u_3) (N : Type u_4) [Mul M] [Mul N] : M × N →ₙ* N
--|   Given magmas `M`, `N`, the natural projection homomorphism from `M × N` to `N`.
-- total

--| def AddHom.snd.{u_3, u_4} (M : Type u_3) (N : Type u_4) [Add M] [Add N] : M × N →ₙ+ N
--|   Given additive magmas `A`, `B`, the natural projection homomorphism from `A × B` to `B`
-- total

--| def MulHom.prod.{u_3, u_4, u_5} {M : Type u_3} {N : Type u_4} {P : Type u_5} [Mul M]
--|    [Mul N] [Mul P] (f : M →ₙ* N) (g : M →ₙ* P) : M →ₙ* N × P
--|   Combine two `MonoidHom`s `f : M →ₙ* N`, `g : M →ₙ* P` into `f.prod g : M →ₙ* (N × P)` given by
--|   `(f.prod g) x = (f x, g x)`.
-- total

--| def AddHom.prod.{u_3, u_4, u_5} {M : Type u_3} {N : Type u_4} {P : Type u_5} [Add M]
--|    [Add N] [Add P] (f : M →ₙ+ N) (g : M →ₙ+ P) : M →ₙ+ N × P
--|   Combine two `AddMonoidHom`s `f : AddHom M N`, `g : AddHom M P` into `f.prod g : AddHom M (N ×
--|   P)` given by `(f.prod g) x = (f x, g x)`
-- total

--| def MulHom.prodMap.{u_3, u_4, u_6, u_7} {M : Type u_3} {N : Type u_4} {M' : Type u_6}
--|    {N' : Type u_7} [Mul M] [Mul N] [Mul M'] [Mul N'] (f : M →ₙ* M') (g : N →ₙ* N') :
--|    M × N →ₙ* M' × N'
--|   `Prod.map` as a `MonoidHom`.
-- total

--| def AddHom.prodMap.{u_3, u_4, u_6, u_7} {M : Type u_3} {N : Type u_4} {M' : Type u_6}
--|    {N' : Type u_7} [Add M] [Add N] [Add M'] [Add N'] (f : M →ₙ+ M') (g : N →ₙ+ N') :
--|    M × N →ₙ+ M' × N'
--|   `Prod.map` as an `AddMonoidHom`
-- total

--| def MulHom.coprod.{u_3, u_4, u_5} {M : Type u_3} {N : Type u_4} {P : Type u_5} [Mul M]
--|    [Mul N] [CommSemigroup P] (f : M →ₙ* P) (g : N →ₙ* P) : M × N →ₙ* P
--|   Coproduct of two `MulHom`s with the same codomain: `f.coprod g (p : M × N) = f p.1 * g p.2`.
--|   (Commutative codomain; for the general case, see `MulHom.noncommCoprod`)
-- total

--| def AddHom.coprod.{u_3, u_4, u_5} {M : Type u_3} {N : Type u_4} {P : Type u_5} [Add M]
--|    [Add N] [AddCommSemigroup P] (f : M →ₙ+ P) (g : N →ₙ+ P) : M × N →ₙ+ P
--|   Coproduct of two `AddHom`s with the same codomain: `f.coprod g (p : M × N) = f p.1 + g p.2`.
--|   (Commutative codomain; for the general case, see `AddHom.noncommCoprod`)
-- total

--| def MonoidHom.fst.{u_3, u_4} (M : Type u_3) (N : Type u_4) [MulOneClass M]
--|    [MulOneClass N] : M × N →* M
--|   Given monoids `M`, `N`, the natural projection homomorphism from `M × N` to `M`.
-- total

--| def AddMonoidHom.fst.{u_3, u_4} (M : Type u_3) (N : Type u_4) [AddZeroClass M]
--|    [AddZeroClass N] : M × N →+ M
--|   Given additive monoids `A`, `B`, the natural projection homomorphism from `A × B` to `A`
-- total

--| def MonoidHom.snd.{u_3, u_4} (M : Type u_3) (N : Type u_4) [MulOneClass M]
--|    [MulOneClass N] : M × N →* N
--|   Given monoids `M`, `N`, the natural projection homomorphism from `M × N` to `N`.
-- total

--| def AddMonoidHom.snd.{u_3, u_4} (M : Type u_3) (N : Type u_4) [AddZeroClass M]
--|    [AddZeroClass N] : M × N →+ N
--|   Given additive monoids `A`, `B`, the natural projection homomorphism from `A × B` to `B`
-- total

--| def MonoidHom.inl.{u_3, u_4} (M : Type u_3) (N : Type u_4) [MulOneClass M]
--|    [MulOneClass N] : M →* M × N
--|   Given monoids `M`, `N`, the natural inclusion homomorphism from `M` to `M × N`.
-- total

--| def AddMonoidHom.inl.{u_3, u_4} (M : Type u_3) (N : Type u_4) [AddZeroClass M]
--|    [AddZeroClass N] : M →+ M × N
--|   Given additive monoids `A`, `B`, the natural inclusion homomorphism from `A` to `A × B`.
-- total

--| def MonoidHom.inr.{u_3, u_4} (M : Type u_3) (N : Type u_4) [MulOneClass M]
--|    [MulOneClass N] : N →* M × N
--|   Given monoids `M`, `N`, the natural inclusion homomorphism from `N` to `M × N`.
-- total

--| def AddMonoidHom.inr.{u_3, u_4} (M : Type u_3) (N : Type u_4) [AddZeroClass M]
--|    [AddZeroClass N] : N →+ M × N
--|   Given additive monoids `A`, `B`, the natural inclusion homomorphism from `B` to `A × B`.
-- total

--| def MonoidHom.prod.{u_3, u_4, u_5} {M : Type u_3} {N : Type u_4} {P : Type u_5}
--|    [MulOneClass M] [MulOneClass N] [MulOneClass P] (f : M →* N) (g : M →* P) :
--|    M →* N × P
--|   Combine two `MonoidHom`s `f : M →* N`, `g : M →* P` into `f.prod g : M →* N × P` given by
--|   `(f.prod g) x = (f x, g x)`.
-- total

--| def AddMonoidHom.prod.{u_3, u_4, u_5} {M : Type u_3} {N : Type u_4} {P : Type u_5}
--|    [AddZeroClass M] [AddZeroClass N] [AddZeroClass P] (f : M →+ N) (g : M →+ P) :
--|    M →+ N × P
--|   Combine two `AddMonoidHom`s `f : M →+ N`, `g : M →+ P` into `f.prod g : M →+ N × P` given by
--|   `(f.prod g) x = (f x, g x)`
-- total

--| def MonoidHom.prodMap.{u_3, u_4, u_6, u_7} {M : Type u_3} {N : Type u_4} [MulOneClass M]
--|    [MulOneClass N] {M' : Type u_6} {N' : Type u_7} [MulOneClass M'] [MulOneClass N']
--|    (f : M →* M') (g : N →* N') : M × N →* M' × N'
--|   `Prod.map` as a `MonoidHom`.
-- total

--| def AddMonoidHom.prodMap.{u_3, u_4, u_6, u_7} {M : Type u_3} {N : Type u_4}
--|    [AddZeroClass M] [AddZeroClass N] {M' : Type u_6} {N' : Type u_7} [AddZeroClass M']
--|    [AddZeroClass N'] (f : M →+ M') (g : N →+ N') : M × N →+ M' × N'
--|   `Prod.map` as an `AddMonoidHom`.
-- total

--| def MonoidHom.coprod.{u_3, u_4, u_5} {M : Type u_3} {N : Type u_4} {P : Type u_5}
--|    [MulOneClass M] [MulOneClass N] [CommMonoid P] (f : M →* P) (g : N →* P) :
--|    M × N →* P
--|   Coproduct of two `MonoidHom`s with the same codomain: `f.coprod g (p : M × N) = f p.1 * g
--|   p.2`. (Commutative case; for the general case, see `MonoidHom.noncommCoprod`.)
-- total

--| def AddMonoidHom.coprod.{u_3, u_4, u_5} {M : Type u_3} {N : Type u_4} {P : Type u_5}
--|    [AddZeroClass M] [AddZeroClass N] [AddCommMonoid P] (f : M →+ P) (g : N →+ P) :
--|    M × N →+ P
--|   Coproduct of two `AddMonoidHom`s with the same codomain: `f.coprod g (p : M × N) = f p.1 + g
--|   p.2`. (Commutative case; for the general case, see `AddHom.noncommCoprod`.)
-- total

--| def MulEquiv.prodComm.{u_3, u_4} {M : Type u_3} {N : Type u_4} [MulOneClass M]
--|    [MulOneClass N] : M × N ≃* N × M
--|   The equivalence between `M × N` and `N × M` given by swapping the components is
--|   multiplicative.
-- total

--| def AddEquiv.prodComm.{u_3, u_4} {M : Type u_3} {N : Type u_4} [AddZeroClass M]
--|    [AddZeroClass N] : M × N ≃+ N × M
--|   The equivalence between `M × N` and `N × M` given by swapping the components is additive.
-- total

--| def MulEquiv.prodAssoc.{u_3, u_4, u_5} {M : Type u_3} {N : Type u_4} {P : Type u_5}
--|    [MulOneClass M] [MulOneClass N] [MulOneClass P] : (M × N) × P ≃* M × N × P
--|   The equivalence between `(M × N) × P` and `M × (N × P)` is multiplicative.
-- total

--| def AddEquiv.prodAssoc.{u_3, u_4, u_5} {M : Type u_3} {N : Type u_4} {P : Type u_5}
--|    [AddZeroClass M] [AddZeroClass N] [AddZeroClass P] : (M × N) × P ≃+ M × N × P
--|   The equivalence between `(M × N) × P` and `M × (N × P)` is additive.
-- total

--| def MulEquiv.prodProdProdComm.{u_3, u_4, u_6, u_7} (M : Type u_3) (N : Type u_4)
--|    [MulOneClass M] [MulOneClass N] (M' : Type u_6) (N' : Type u_7) [MulOneClass N']
--|    [MulOneClass M'] : (M × N) × M' × N' ≃* (M × M') × N × N'
--|   Four-way commutativity of `Prod`. The name matches `mul_mul_mul_comm`.
-- total

--| def AddEquiv.prodProdProdComm.{u_3, u_4, u_6, u_7} (M : Type u_3) (N : Type u_4)
--|    [AddZeroClass M] [AddZeroClass N] (M' : Type u_6) (N' : Type u_7) [AddZeroClass N']
--|    [AddZeroClass M'] : (M × N) × M' × N' ≃+ (M × M') × N × N'
--|   Four-way commutativity of `Prod`. The name matches `mul_mul_mul_comm`
-- total

--| def MulEquiv.prodCongr.{u_3, u_4, u_6, u_7} {M : Type u_3} {N : Type u_4} [MulOneClass M]
--|    [MulOneClass N] {M' : Type u_6} {N' : Type u_7} [MulOneClass N'] [MulOneClass M']
--|    (f : M ≃* M') (g : N ≃* N') : M × N ≃* M' × N'
--|   Product of multiplicative isomorphisms; the maps come from `Equiv.prodCongr`.
-- total

--| def AddEquiv.prodCongr.{u_3, u_4, u_6, u_7} {M : Type u_3} {N : Type u_4} [AddZeroClass M]
--|    [AddZeroClass N] {M' : Type u_6} {N' : Type u_7} [AddZeroClass N'] [AddZeroClass M']
--|    (f : M ≃+ M') (g : N ≃+ N') : M × N ≃+ M' × N'
--|   Product of additive isomorphisms; the maps come from `Equiv.prodCongr`.
-- total

--| def MulEquiv.uniqueProd.{u_3, u_4} {M : Type u_3} {N : Type u_4} [MulOneClass M]
--|    [MulOneClass N] [Unique N] : N × M ≃* M
--|   Multiplying by the trivial monoid doesn't change the structure.
--|
--|   This is the `MulEquiv` version of `Equiv.uniqueProd`.
-- total

--| def AddEquiv.uniqueProd.{u_3, u_4} {M : Type u_3} {N : Type u_4} [AddZeroClass M]
--|    [AddZeroClass N] [Unique N] : N × M ≃+ M
--|   Multiplying by the trivial monoid doesn't change the structure.
--|
--|   This is the `AddEquiv` version of `Equiv.uniqueProd`.
-- total

--| def MulEquiv.prodUnique.{u_3, u_4} {M : Type u_3} {N : Type u_4} [MulOneClass M]
--|    [MulOneClass N] [Unique N] : M × N ≃* M
--|   Multiplying by the trivial monoid doesn't change the structure.
--|
--|   This is the `MulEquiv` version of `Equiv.prodUnique`.
-- total

--| def AddEquiv.prodUnique.{u_3, u_4} {M : Type u_3} {N : Type u_4} [AddZeroClass M]
--|    [AddZeroClass N] [Unique N] : M × N ≃+ M
--|   Multiplying by the trivial monoid doesn't change the structure.
--|
--|   This is the `AddEquiv` version of `Equiv.prodUnique`.
-- total

--| def MulEquiv.prodUnits.{u_3, u_4} {M : Type u_3} {N : Type u_4} [Monoid M] [Monoid N] :
--|    (M × N)ˣ ≃* Mˣ × Nˣ
--|   The monoid equivalence between units of a product of two monoids, and the product of the units
--|   of each monoid.
-- total

--| def AddEquiv.prodAddUnits.{u_3, u_4} {M : Type u_3} {N : Type u_4} [AddMonoid M]
--|    [AddMonoid N] : AddUnits (M × N) ≃+ AddUnits M × AddUnits N
--|   The additive monoid equivalence between additive units of a product of two additive monoids,
--|   and the product of the additive units of each additive monoid.
-- total

--| def Units.embedProduct.{u_6} (α : Type u_6) [Monoid α] : αˣ →* α × αᵐᵒᵖ
--|   Canonical homomorphism of monoids from `αˣ` into `α × αᵐᵒᵖ`. Used mainly to define the natural
--|   topology of `αˣ`.
-- total

--| def AddUnits.embedProduct.{u_6} (α : Type u_6) [AddMonoid α] : AddUnits α →+ α × αᵃᵒᵖ
--|   Canonical homomorphism of additive monoids from `AddUnits α` into `α × αᵃᵒᵖ`. Used mainly to
--|   define the natural topology of `AddUnits α`.
-- total

--| def mulMulHom.{u_6} {α : Type u_6} [CommSemigroup α] : α × α →ₙ* α
--|   Multiplication as a multiplicative homomorphism.
-- total

--| def addAddHom.{u_6} {α : Type u_6} [AddCommSemigroup α] : α × α →ₙ+ α
--|   Addition as an additive homomorphism.
-- total

--| def mulMonoidHom.{u_6} {α : Type u_6} [CommMonoid α] : α × α →* α
--|   Multiplication as a monoid homomorphism.
-- total

--| def addAddMonoidHom.{u_6} {α : Type u_6} [AddCommMonoid α] : α × α →+ α
--|   Addition as an additive monoid homomorphism.
-- total

--| def divMonoidHom.{u_6} {α : Type u_6} [DivisionCommMonoid α] : α × α →* α
--|   Division as a monoid homomorphism.
-- total

--| def subAddMonoidHom.{u_6} {α : Type u_6} [SubtractionCommMonoid α] : α × α →+ α
--|   Subtraction as an additive monoid homomorphism.
-- total

/-! ## Tags of operations not declared in this module -/
