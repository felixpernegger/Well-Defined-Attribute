module

public import Mathlib.Algebra.Group.Hom.Defs
import all Mathlib.Algebra.Group.Hom.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Basic.IsEmpty.Defs
public import WellDefinedMathlib.Mathlib.Logic.Function.Iterate

/-!
# Well-definedness tags for `Mathlib.Algebra.Group.Hom.Defs`

Mirror of `Mathlib.Algebra.Group.Hom.Defs` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Algebra.Group.Hom.Defs`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance ZeroHom.funLike.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Zero M] [Zero N] :
--|    FunLike (ZeroHom M N) M N

--| instance OneHom.funLike.{u_4, u_5} {M : Type u_4} {N : Type u_5} [One M] [One N] :
--|    FunLike (OneHom M N) M N

--| def LibraryNote.hom_simp_lemma_priority : Batteries.Util.LibraryNote
--|   The hom class hierarchy allows for a single lemma, such as `map_one`, to apply to a large
--|   variety of morphism types, so long as they have an instance of `OneHomClass`. For example,
--|   this applies to to `MonoidHom`, `RingHom`, `AlgHom`, `StarAlgHom`, as well as their `Equiv`
--|   variants, etc. However, precisely because these lemmas are so widely applicable, they keys in
--|   the `simp` discrimination tree are necessarily highly non-specific. For example, the key for
--|   `map_one` is `@DFunLike.coe _ _ _ _ _ 1`.
--|
--|   …
-- skip: a library note

--| def OneHomClass.toOneHom.{u_4, u_5, u_9} {M : Type u_4} {N : Type u_5} {F : Type u_9}
--|    [One M] [One N] [FunLike F M N] [OneHomClass F M N] (f : F) : OneHom M N
--|   Turn an element of a type `F` satisfying `OneHomClass F M N` into an actual `OneHom`. This is
--|   declared as the default coercion from `F` to `OneHom M N`.
-- total

--| def ZeroHomClass.toZeroHom.{u_4, u_5, u_9} {M : Type u_4} {N : Type u_5} {F : Type u_9}
--|    [Zero M] [Zero N] [FunLike F M N] [ZeroHomClass F M N] (f : F) : ZeroHom M N
--|   Turn an element of a type `F` satisfying `ZeroHomClass F M N` into an actual `ZeroHom`. This
--|   is declared as the default coercion from `F` to `ZeroHom M N`.
-- total

--| instance instCoeTCOneHomOfOneHomClass.{u_4, u_5, u_9} {M : Type u_4} {N : Type u_5}
--|    {F : Type u_9} [One M] [One N] [FunLike F M N] [OneHomClass F M N] :
--|    CoeTC F (OneHom M N)

--| instance instCoeTCZeroHomOfZeroHomClass.{u_4, u_5, u_9} {M : Type u_4} {N : Type u_5}
--|    {F : Type u_9} [Zero M] [Zero N] [FunLike F M N] [ZeroHomClass F M N] :
--|    CoeTC F (ZeroHom M N)

--| instance MulHom.funLike.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Mul M] [Mul N] :
--|    FunLike (M →ₙ* N) M N

--| instance AddHom.funLike.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Add M] [Add N] :
--|    FunLike (M →ₙ+ N) M N

--| def MulHomClass.toMulHom.{u_4, u_5, u_9} {M : Type u_4} {N : Type u_5} {F : Type u_9}
--|    [Mul M] [Mul N] [FunLike F M N] [MulHomClass F M N] (f : F) : M →ₙ* N
--|   Turn an element of a type `F` satisfying `MulHomClass F M N` into an actual `MulHom`. This is
--|   declared as the default coercion from `F` to `M →ₙ* N`.
-- total

--| def AddHomClass.toAddHom.{u_4, u_5, u_9} {M : Type u_4} {N : Type u_5} {F : Type u_9}
--|    [Add M] [Add N] [FunLike F M N] [AddHomClass F M N] (f : F) : M →ₙ+ N
--|   Turn an element of a type `F` satisfying `AddHomClass F M N` into an actual `AddHom`. This is
--|   declared as the default coercion from `F` to `M →ₙ+ N`.
-- total

--| instance instCoeTCMulHomOfMulHomClass.{u_4, u_5, u_9} {M : Type u_4} {N : Type u_5}
--|    {F : Type u_9} [Mul M] [Mul N] [FunLike F M N] [MulHomClass F M N] :
--|    CoeTC F (M →ₙ* N)

--| instance instCoeTCAddHomOfAddHomClass.{u_4, u_5, u_9} {M : Type u_4} {N : Type u_5}
--|    {F : Type u_9} [Add M] [Add N] [FunLike F M N] [AddHomClass F M N] :
--|    CoeTC F (M →ₙ+ N)

--| instance MonoidHom.instFunLike.{u_4, u_5} {M : Type u_4} {N : Type u_5} [MulOne M] [MulOne N] :
--|    FunLike (M →* N) M N

--| instance AddMonoidHom.instFunLike.{u_4, u_5} {M : Type u_4} {N : Type u_5} [AddZero M]
--|    [AddZero N] : FunLike (M →+ N) M N

--| def MonoidHom.ofClass.{u_4, u_5, u_9} {M : Type u_4} {N : Type u_5} {F : Type u_9}
--|    [MulOne M] [MulOne N] [FunLike F M N] [MonoidHomClass F M N] (f : F) : M →* N
--|   Turn an element of a type `F` satisfying `MonoidHomClass F M N` into an actual `MonoidHom`.
--|   This is declared as the default coercion from `F` to `M →* N`.
-- total

--| def AddMonoidHom.ofClass.{u_4, u_5, u_9} {M : Type u_4} {N : Type u_5} {F : Type u_9}
--|    [AddZero M] [AddZero N] [FunLike F M N] [AddMonoidHomClass F M N] (f : F) : M →+ N
--|   Turn an element of a type `F` satisfying `AddMonoidHomClass F M N` into an actual
--|   `AddMonoidHom`. This is declared as the default coercion from `F` to `M →+ N`.
-- total

--| def MonoidHomClass.toMonoidHom.{u_4, u_5, u_9} {M : Type u_4} {N : Type u_5}
--|    {F : Type u_9} [MulOne M] [MulOne N] [FunLike F M N] [MonoidHomClass F M N]
--|    (f : F) : M →* N
--|   **Alias** of `MonoidHom.ofClass`.
--|
--|   ---
--|
--|   Turn an element of a type `F` satisfying `MonoidHomClass F M N` into an actual `MonoidHom`.
--|   This is declared as the default coercion from `F` to `M →* N`.
-- total

--| def AddMonoidHomClass.toAddMonoidHom.{u_4, u_5, u_9} {M : Type u_4} {N : Type u_5}
--|    {F : Type u_9} [AddZero M] [AddZero N] [FunLike F M N] [AddMonoidHomClass F M N]
--|    (f : F) : M →+ N
--|   **Alias** of `AddMonoidHom.ofClass`.
--|
--|   ---
--|
--|   Turn an element of a type `F` satisfying `AddMonoidHomClass F M N` into an actual
--|   `AddMonoidHom`. This is declared as the default coercion from `F` to `M →+ N`.
-- total

--| instance instCoeTCMonoidHomOfMonoidHomClass.{u_4, u_5, u_9} {M : Type u_4} {N : Type u_5}
--|    {F : Type u_9} [MulOne M] [MulOne N] [FunLike F M N] [MonoidHomClass F M N] :
--|    CoeTC F (M →* N)

--| instance instCoeTCAddMonoidHomOfAddMonoidHomClass.{u_4, u_5, u_9} {M : Type u_4} {N : Type u_5}
--|    {F : Type u_9} [AddZero M] [AddZero N] [FunLike F M N] [AddMonoidHomClass F M N] :
--|    CoeTC F (M →+ N)

--| instance MonoidHom.coeToOneHom.{u_4, u_5} {M : Type u_4} {N : Type u_5} [MulOne M] [MulOne N] :
--|    Coe (M →* N) (OneHom M N)

--| instance AddMonoidHom.coeToZeroHom.{u_4, u_5} {M : Type u_4} {N : Type u_5} [AddZero M]
--|    [AddZero N] : Coe (M →+ N) (ZeroHom M N)

--| instance MonoidHom.coeToMulHom.{u_4, u_5} {M : Type u_4} {N : Type u_5} [MulOne M] [MulOne N] :
--|    Coe (M →* N) (M →ₙ* N)

--| instance AddMonoidHom.coeToAddHom.{u_4, u_5} {M : Type u_4} {N : Type u_5} [AddZero M]
--|    [AddZero N] : Coe (M →+ N) (M →ₙ+ N)

--| def MonoidHom.mk'.{u_4, u_7} {M : Type u_4} {G : Type u_7} [Group G] [MulOneClass M]
--|    (f : M → G) (map_mul : ∀ (a b : M), f (a * b) = f a * f b) : M →* G
--|   Makes a group homomorphism from a proof that the map preserves multiplication.
-- total

--| def AddMonoidHom.mk'.{u_4, u_7} {M : Type u_4} {G : Type u_7} [AddGroup G]
--|    [AddZeroClass M] (f : M → G) (map_add : ∀ (a b : M), f (a + b) = f a + f b) : M →+ G
--|   Makes an additive group homomorphism from a proof that the map preserves addition.
-- total

--| def OneHom.copy.{u_4, u_5} {M : Type u_4} {N : Type u_5} [One M] [One N] (f : OneHom M N)
--|    (f' : M → N) (h : f' = ⇑f) : OneHom M N
--|   Copy of a `OneHom` with a new `toFun` equal to the old one. Useful to fix definitional
--|   equalities.
-- total

--| def ZeroHom.copy.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Zero M] [Zero N]
--|    (f : ZeroHom M N) (f' : M → N) (h : f' = ⇑f) : ZeroHom M N
--|   Copy of a `ZeroHom` with a new `toFun` equal to the old one. Useful to fix definitional
--|   equalities.
-- total

--| def MulHom.copy.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Mul M] [Mul N] (f : M →ₙ* N)
--|    (f' : M → N) (h : f' = ⇑f) : M →ₙ* N
--|   Copy of a `MulHom` with a new `toFun` equal to the old one. Useful to fix definitional
--|   equalities.
-- total

--| def AddHom.copy.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Add M] [Add N] (f : M →ₙ+ N)
--|    (f' : M → N) (h : f' = ⇑f) : M →ₙ+ N
--|   Copy of an `AddHom` with a new `toFun` equal to the old one. Useful to fix definitional
--|   equalities.
-- total

--| def MonoidHom.copy.{u_4, u_5} {M : Type u_4} {N : Type u_5} [MulOne M] [MulOne N]
--|    (f : M →* N) (f' : M → N) (h : f' = ⇑f) : M →* N
--|   Copy of a `MonoidHom` with a new `toFun` equal to the old one. Useful to fix definitional
--|   equalities.
-- total

--| def AddMonoidHom.copy.{u_4, u_5} {M : Type u_4} {N : Type u_5} [AddZero M] [AddZero N]
--|    (f : M →+ N) (f' : M → N) (h : f' = ⇑f) : M →+ N
--|   Copy of an `AddMonoidHom` with a new `toFun` equal to the old one. Useful to fix definitional
--|   equalities.
-- total

--| def OneHom.id.{u_10} (M : Type u_10) [One M] : OneHom M M
--|   The identity map from a type with 1 to itself.
-- total

--| def ZeroHom.id.{u_10} (M : Type u_10) [Zero M] : ZeroHom M M
--|   The identity map from a type with zero to itself.
-- total

--| def MulHom.id.{u_10} (M : Type u_10) [Mul M] : M →ₙ* M
--|   The identity map from a type with multiplication to itself.
-- total

--| def AddHom.id.{u_10} (M : Type u_10) [Add M] : M →ₙ+ M
--|   The identity map from a type with addition to itself.
-- total

--| def MonoidHom.id.{u_10} (M : Type u_10) [MulOne M] : M →* M
--|   The identity map from a monoid to itself.
-- total

--| def AddMonoidHom.id.{u_10} (M : Type u_10) [AddZero M] : M →+ M
--|   The identity map from an additive monoid to itself.
-- total

--| def OneHom.comp.{u_4, u_5, u_6} {M : Type u_4} {N : Type u_5} {P : Type u_6} [One M]
--|    [One N] [One P] (hnp : OneHom N P) (hmn : OneHom M N) : OneHom M P
--|   Composition of `OneHom`s as a `OneHom`.
-- total

--| def ZeroHom.comp.{u_4, u_5, u_6} {M : Type u_4} {N : Type u_5} {P : Type u_6} [Zero M]
--|    [Zero N] [Zero P] (hnp : ZeroHom N P) (hmn : ZeroHom M N) : ZeroHom M P
--|   Composition of `ZeroHom`s as a `ZeroHom`.
-- total

--| def MulHom.comp.{u_4, u_5, u_6} {M : Type u_4} {N : Type u_5} {P : Type u_6} [Mul M]
--|    [Mul N] [Mul P] (hnp : N →ₙ* P) (hmn : M →ₙ* N) : M →ₙ* P
--|   Composition of `MulHom`s as a `MulHom`.
-- total

--| def AddHom.comp.{u_4, u_5, u_6} {M : Type u_4} {N : Type u_5} {P : Type u_6} [Add M]
--|    [Add N] [Add P] (hnp : N →ₙ+ P) (hmn : M →ₙ+ N) : M →ₙ+ P
--|   Composition of `AddHom`s as an `AddHom`.
-- total

--| def MonoidHom.comp.{u_4, u_5, u_6} {M : Type u_4} {N : Type u_5} {P : Type u_6} [MulOne M]
--|    [MulOne N] [MulOne P] (hnp : N →* P) (hmn : M →* N) : M →* P
--|   Composition of monoid morphisms as a monoid morphism.
-- total

--| def AddMonoidHom.comp.{u_4, u_5, u_6} {M : Type u_4} {N : Type u_5} {P : Type u_6}
--|    [AddZero M] [AddZero N] [AddZero P] (hnp : N →+ P) (hmn : M →+ N) : M →+ P
--|   Composition of additive monoid morphisms as an additive monoid morphism.
-- total

--| def OneHom.inverse.{u_4, u_5} {M : Type u_4} {N : Type u_5} [One M] [One N]
--|    (f : OneHom M N) (g : N → M) (h₁ : Function.LeftInverse g ⇑f) : OneHom N M
--|   Makes a `OneHom` inverse from the bijective inverse of a `OneHom`
-- total

--| def ZeroHom.inverse.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Zero M] [Zero N]
--|    (f : ZeroHom M N) (g : N → M) (h₁ : Function.LeftInverse g ⇑f) : ZeroHom N M
--|   Make a `ZeroHom` inverse from the bijective inverse of a `ZeroHom`
-- total

--| def MulHom.inverse.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Mul M] [Mul N] (f : M →ₙ* N)
--|    (g : N → M) (h₁ : Function.LeftInverse g ⇑f) (h₂ : Function.RightInverse g ⇑f) :
--|    N →ₙ* M
--|   Makes a multiplicative inverse from a bijection which preserves multiplication.
-- total

--| def AddHom.inverse.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Add M] [Add N] (f : M →ₙ+ N)
--|    (g : N → M) (h₁ : Function.LeftInverse g ⇑f) (h₂ : Function.RightInverse g ⇑f) :
--|    N →ₙ+ M
--|   Makes an additive inverse from a bijection which preserves addition.
-- total

--| def MonoidHom.inverse.{u_10, u_11} {A : Type u_10} {B : Type u_11} [Monoid A] [Monoid B]
--|    (f : A →* B) (g : B → A) (h₁ : Function.LeftInverse g ⇑f)
--|    (h₂ : Function.RightInverse g ⇑f) : B →* A
--|   The inverse of a bijective `MonoidHom` is a `MonoidHom`.
-- total

--| def AddMonoidHom.inverse.{u_10, u_11} {A : Type u_10} {B : Type u_11} [AddMonoid A]
--|    [AddMonoid B] (f : A →+ B) (g : B → A) (h₁ : Function.LeftInverse g ⇑f)
--|    (h₂ : Function.RightInverse g ⇑f) : B →+ A
--|   The inverse of a bijective `AddMonoidHom` is an `AddMonoidHom`.
-- total

--| def Monoid.End.{u_4} (M : Type u_4) [MulOne M] : Type u_4
--|   The monoid of endomorphisms.
-- total

--| def AddMonoid.End.{u_4} (M : Type u_4) [AddZero M] : Type u_4
--|   The monoid of endomorphisms.
-- total

--| instance AddMonoid.End.instFunLike.{u_4} (M : Type u_4) [AddZero M] :
--|    FunLike (AddMonoid.End M) M M

--| instance Monoid.End.instFunLike.{u_4} (M : Type u_4) [MulOne M] : FunLike (Monoid.End M) M M

--| instance AddMonoid.End.instOne.{u_4} (M : Type u_4) [AddZero M] : One (AddMonoid.End M)

--| instance Monoid.End.instOne.{u_4} (M : Type u_4) [MulOne M] : One (Monoid.End M)

--| instance AddMonoid.End.instMul.{u_4} (M : Type u_4) [AddZero M] : Mul (AddMonoid.End M)

--| instance Monoid.End.instMul.{u_4} (M : Type u_4) [MulOne M] : Mul (Monoid.End M)

--| instance Monoid.End.instMonoid.{u_4} (M : Type u_4) [MulOne M] : Monoid (Monoid.End M)

--| instance AddMonoid.End.instMonoid.{u_4} (M : Type u_4) [AddZero M] : Monoid (AddMonoid.End M)

--| instance instOneOneHom.{u_4, u_5} {M : Type u_4} {N : Type u_5} [One M] [One N] :
--|    One (OneHom M N)

--| instance instZeroZeroHom.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Zero M] [Zero N] :
--|    Zero (ZeroHom M N)

--| instance instOneMulHom.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Mul M] [MulOneClass N] :
--|    One (M →ₙ* N)

--| instance instZeroAddHom.{u_4, u_5} {M : Type u_4} {N : Type u_5} [Add M] [AddZeroClass N] :
--|    Zero (M →ₙ+ N)

--| instance instOneMonoidHom.{u_4, u_5} {M : Type u_4} {N : Type u_5} [MulOne M] [MulOneClass N] :
--|    One (M →* N)

--| instance instZeroAddMonoidHom.{u_4, u_5} {M : Type u_4} {N : Type u_5} [AddZero M]
--|    [AddZeroClass N] : Zero (M →+ N)

/-! ## Tags of operations not declared in this module -/
