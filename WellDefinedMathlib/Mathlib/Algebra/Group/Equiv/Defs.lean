module

public import Mathlib.Algebra.Group.Equiv.Defs
import all Mathlib.Algebra.Group.Equiv.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Hom.Defs
public import WellDefinedMathlib.Mathlib.Logic.Equiv.Defs

/-!
# Well-definedness tags for `Mathlib.Algebra.Group.Equiv.Defs`

Mirror of `Mathlib.Algebra.Group.Equiv.Defs` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Algebra.Group.Equiv.Defs`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MulEquivClass.toMulEquiv.{u_1, u_2, u_3} {F : Type u_1} {α : Type u_2} {β : Type u_3}
--|    [EquivLike F α β] [Mul α] [Mul β] [MulEquivClass F α β] (f : F) : α ≃* β
--|   Turn an element of a type `F` satisfying `MulEquivClass F α β` into an actual `MulEquiv`. This
--|   is declared as the default coercion from `F` to `α ≃* β`.
-- total

--| def AddEquivClass.toAddEquiv.{u_1, u_2, u_3} {F : Type u_1} {α : Type u_2} {β : Type u_3}
--|    [EquivLike F α β] [Add α] [Add β] [AddEquivClass F α β] (f : F) : α ≃+ β
--|   Turn an element of a type `F` satisfying `AddEquivClass F α β` into an actual `AddEquiv`. This
--|   is declared as the default coercion from `F` to `α ≃+ β`.
-- total

--| instance instCoeTCMulEquivOfMulEquivClass.{u_1, u_2, u_3} {F : Type u_1} {α : Type u_2}
--|    {β : Type u_3} [EquivLike F α β] [Mul α] [Mul β] [MulEquivClass F α β] :
--|    CoeTC F (α ≃* β)

--| instance instCoeTCAddEquivOfAddEquivClass.{u_1, u_2, u_3} {F : Type u_1} {α : Type u_2}
--|    {β : Type u_3} [EquivLike F α β] [Add α] [Add β] [AddEquivClass F α β] :
--|    CoeTC F (α ≃+ β)

--| instance AddEquiv.instEquivLike.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Add M] [Add N] :
--|    EquivLike (M ≃+ N) M N

--| instance MulEquiv.instEquivLike.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Mul M] [Mul N] :
--|    EquivLike (M ≃* N) M N

--| instance AddEquiv.instCoeFunForall.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Add M] [Add N] :
--|    CoeFun (M ≃+ N) fun x ↦ M → N

--| instance MulEquiv.instCoeFunForall.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Mul M] [Mul N] :
--|    CoeFun (M ≃* N) fun x ↦ M → N

--| def MulEquiv.mk'.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Mul M] [Mul N] (f : M ≃ N)
--|    (h : ∀ (x y : M), f (x * y) = f x * f y) : M ≃* N
--|   Makes a multiplicative isomorphism from a bijection which preserves multiplication.
-- total

--| def AddEquiv.mk'.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Add M] [Add N] (f : M ≃ N)
--|    (h : ∀ (x y : M), f (x + y) = f x + f y) : M ≃+ N
--|   Makes an additive isomorphism from a bijection which preserves addition.
-- total

--| def MulEquiv.refl.{u_9} (M : Type u_9) [Mul M] : M ≃* M
--|   The identity map is a multiplicative isomorphism.
-- total

--| def AddEquiv.refl.{u_9} (M : Type u_9) [Add M] : M ≃+ M
--|   The identity map is an additive isomorphism.
-- total

--| def MulEquiv.symm.{u_9, u_10} {M : Type u_9} {N : Type u_10} [Mul M] [Mul N]
--|    (h : M ≃* N) : N ≃* M
--|   The inverse of an isomorphism is an isomorphism.
-- total

--| def AddEquiv.symm.{u_9, u_10} {M : Type u_9} {N : Type u_10} [Add M] [Add N]
--|    (h : M ≃+ N) : N ≃+ M
--|   The inverse of an isomorphism is an isomorphism.
-- total

--| def MulEquiv.Simps.symm_apply.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Mul M] [Mul N]
--|    (e : M ≃* N) : N → M
--|   See Note [custom simps projection]
-- skip: custom simps projection

--| def AddEquiv.Simps.symm_apply.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Add M] [Add N]
--|    (e : M ≃+ N) : N → M
--|   See Note [custom simps projection]
-- skip: custom simps projection

--| def MulEquiv.trans.{u_4, u_5, u_6} {M : Type u_4} {N : Type u_5} {P : Type u_6} [Mul M]
--|    [Mul N] [Mul P] (h1 : M ≃* N) (h2 : N ≃* P) : M ≃* P
--|   Transitivity of multiplication-preserving isomorphisms
-- total

--| def AddEquiv.trans.{u_4, u_5, u_6} {M : Type u_4} {N : Type u_5} {P : Type u_6} [Add M]
--|    [Add N] [Add P] (h1 : M ≃+ N) (h2 : N ≃+ P) : M ≃+ P
--|   Transitivity of addition-preserving isomorphisms
-- total

--| def MulEquiv.symmEquiv.{u_9, u_10} (P : Type u_9) (Q : Type u_10) [Mul P] [Mul Q] :
--|    P ≃* Q ≃ (Q ≃* P)
--|   `MulEquiv.symm` defines an equivalence between `α ≃* β` and `β ≃* α`.
-- total

--| def AddEquiv.symmEquiv.{u_9, u_10} (P : Type u_9) (Q : Type u_10) [Add P] [Add Q] :
--|    P ≃+ Q ≃ (Q ≃+ P)
--|   `AddEquiv.symm` defines an equivalence between `α ≃+ β` and `β ≃+ α`
-- total

--| def MulEquiv.cast.{u_9, u_10} {ι : Type u_9} {M : ι → Type u_10} [(i : ι) → Mul (M i)]
--|    {i j : ι} (h : i = j) : M i ≃* M j
--|   `Equiv.cast (congrArg _ h)` as a `MulEquiv`.
--|
--|   Note that unlike `Equiv.cast`, this takes an equality of indices rather than an equality of
--|   types, to avoid having to deal with an equality of the algebraic structure itself.
-- total

--| def AddEquiv.cast.{u_9, u_10} {ι : Type u_9} {M : ι → Type u_10} [(i : ι) → Add (M i)]
--|    {i j : ι} (h : i = j) : M i ≃+ M j
--|   `Equiv.cast (congrArg _ h)` as an `AddEquiv`.
--|
--|   Note that unlike `Equiv.cast`, this takes an equality of indices rather than an equality of
--|   types, to avoid having to deal with an equality of the algebraic structure itself.
-- total

--| def MulEquiv.ofBijective.{u_10, u_11, u_9} {M : Type u_9} {N : Type u_10} {F : Type u_11}
--|    [Mul M] [Mul N] [FunLike F M N] [MulHomClass F M N] (f : F)
--|    (hf : Function.Bijective ⇑f) : M ≃* N
--|   A bijective `Semigroup` homomorphism is an isomorphism
-- total

--| def AddEquiv.ofBijective.{u_10, u_11, u_9} {M : Type u_9} {N : Type u_10} {F : Type u_11}
--|    [Add M] [Add N] [FunLike F M N] [AddHomClass F M N] (f : F)
--|    (hf : Function.Bijective ⇑f) : M ≃+ N
--|   A bijective `AddSemigroup` homomorphism is an isomorphism
-- total

--| def MulEquiv.toMonoidHom.{u_4, u_5} {M : Type u_4} {N : Type u_5} [MulOneClass M]
--|    [MulOneClass N] (h : M ≃* N) : M →* N
--|   Extract the forward direction of a multiplicative equivalence as a multiplication-preserving
--|   function.
-- total

--| def AddEquiv.toAddMonoidHom.{u_4, u_5} {M : Type u_4} {N : Type u_5} [AddZeroClass M]
--|    [AddZeroClass N] (h : M ≃+ N) : M →+ N
--|   Extract the forward direction of an additive equivalence as an addition-preserving function.
-- total

--| def MulHom.toMulEquiv.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Mul M] [Mul N]
--|    (f : M →ₙ* N) (g : N →ₙ* M) (h₁ : g.comp f = MulHom.id M)
--|    (h₂ : f.comp g = MulHom.id N) : M ≃* N
--|   Given a pair of multiplicative homomorphisms `f`, `g` such that `g.comp f = id` and `f.comp g
--|   = id`, returns a multiplicative equivalence with `toFun = f` and `invFun = g`. This
--|   constructor is useful if the underlying type(s) have specialized `ext` lemmas for
--|   multiplicative homomorphisms.
-- total

--| def AddHom.toAddEquiv.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Add M] [Add N]
--|    (f : M →ₙ+ N) (g : N →ₙ+ M) (h₁ : g.comp f = AddHom.id M)
--|    (h₂ : f.comp g = AddHom.id N) : M ≃+ N
--|   Given a pair of additive homomorphisms `f`, `g` such that `g.comp f = id` and `f.comp g = id`,
--|   returns an additive equivalence with `toFun = f` and `invFun = g`. This constructor is useful
--|   if the underlying type(s) have specialized `ext` lemmas for additive homomorphisms.
-- total

--| def MonoidHom.toMulEquiv.{u_4, u_5} {M : Type u_4} {N : Type u_5} [MulOneClass M]
--|    [MulOneClass N] (f : M →* N) (g : N →* M) (h₁ : g.comp f = MonoidHom.id M)
--|    (h₂ : f.comp g = MonoidHom.id N) : M ≃* N
--|   Given a pair of monoid homomorphisms `f`, `g` such that `g.comp f = id` and `f.comp g = id`,
--|   returns a multiplicative equivalence with `toFun = f` and `invFun = g`.  This constructor is
--|   useful if the underlying type(s) have specialized `ext` lemmas for monoid homomorphisms.
-- total

--| def AddMonoidHom.toAddEquiv.{u_4, u_5} {M : Type u_4} {N : Type u_5} [AddZeroClass M]
--|    [AddZeroClass N] (f : M →+ N) (g : N →+ M) (h₁ : g.comp f = AddMonoidHom.id M)
--|    (h₂ : f.comp g = AddMonoidHom.id N) : M ≃+ N
--|   Given a pair of additive monoid homomorphisms `f`, `g` such that `g.comp f = id` and `f.comp g
--|   = id`, returns an additive equivalence with `toFun = f` and `invFun = g`.  This constructor is
--|   useful if the underlying type(s) have specialized `ext` lemmas for additive monoid
--|   homomorphisms.
-- total

--| def Monoid.End.equiv.{u_9} (M : Type u_9) [MulOne M] : Monoid.End M ≃ (M →* M)
--|   The identity equivalence between the monoid of endomorphisms `Monoid.End M` and the type `M →*
--|   M` of monoid homomorphisms from `M` to itself. `Monoid.End M` is definitionally (but not
--|   reducibly) equal to `M →* M`.
-- total

--| def AddMonoid.End.equiv.{u_9} (M : Type u_9) [AddZero M] : AddMonoid.End M ≃ (M →+ M)
--|   The identity equivalence between the additive monoid of endomorphisms `AddMonoid.End M` and
--|   the type `M →+ M` of additive monoid homomorphisms from `M` to itself. `AddMonoid.End M` is
--|   definitionally (but not reducibly) equal to `M →+ M`.
-- total

/-! ## Tags of operations not declared in this module -/
