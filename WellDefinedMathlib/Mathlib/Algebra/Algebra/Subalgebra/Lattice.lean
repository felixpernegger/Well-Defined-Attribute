module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import all Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Equiv
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Span.Defs
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.Algebra.Subalgebra.Lattice`

Mirror of `Mathlib.Algebra.Algebra.Subalgebra.Lattice` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Algebra.Algebra.Subalgebra.Lattice`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Algebra.adjoin.{u, v} (R : Type u) {A : Type v} [CommSemiring R] [Semiring A]
--|    [Algebra R A] (s : Set A) : Subalgebra R A
--|   The minimal subalgebra that includes `s`.
-- total

--| def Algebra.gi.{u, v} {R : Type u} {A : Type v} [CommSemiring R] [Semiring A]
--|    [Algebra R A] : GaloisInsertion (Algebra.adjoin R) SetLike.coe
--|   Galois insertion between `adjoin` and `coe`.
-- total

--| instance Algebra.instCompleteLatticeSubalgebra.{u, v} {R : Type u} {A : Type v}
--|    [CommSemiring R] [Semiring A] [Algebra R A] : CompleteLattice (Subalgebra R A)

--| instance Algebra.instSubtypeMemSubalgebraMin.{u, u_1} {R : Type u} [CommSemiring R]
--|    {C : Type u_1} [CommSemiring C] [Algebra R C] (S₁ S₂ : Subalgebra R C) :
--|    Algebra ↥(S₁ ⊓ S₂) ↥S₁

--| instance Algebra.instSubtypeMemSubalgebraMin_1.{u, u_1} {R : Type u} [CommSemiring R]
--|    {C : Type u_1} [CommSemiring C] [Algebra R C] (S₁ S₂ : Subalgebra R C) :
--|    Algebra ↥(S₁ ⊓ S₂) ↥S₂

--| def Algebra.toTop.{u, v} {R : Type u} {A : Type v} [CommSemiring R] [Semiring A]
--|    [Algebra R A] : A →ₐ[R] ↥⊤
--|   `AlgHom` to `⊤ : Subalgebra R A`.
-- total

--| def Algebra.botEquivOfInjective.{u, v} {R : Type u} {A : Type v} [CommSemiring R]
--|    [Semiring A] [Algebra R A] (h : Function.Injective ⇑(algebraMap R A)) : ↥⊥ ≃ₐ[R] R
--|   The bottom subalgebra is isomorphic to the base ring.
-- total

--| def Algebra.botEquiv.{u_1, u_2} (F : Type u_1) (R : Type u_2) [Field F] [Semiring R]
--|    [Nontrivial R] [Algebra F R] : ↥⊥ ≃ₐ[F] F
--|   The bottom subalgebra is isomorphic to the field.
-- total

--| def Subalgebra.topEquiv.{u, v} {R : Type u} {A : Type v} [CommSemiring R] [Semiring A]
--|    [Algebra R A] : ↥⊤ ≃ₐ[R] A
--|   The top subalgebra is isomorphic to the algebra.
--|
--|   This is the algebra version of `Submodule.topEquiv`.
-- total

--| instance Subalgebra.instUnique.{u} {R : Type u} [CommSemiring R] : Unique (Subalgebra R R)

--| def Subalgebra.saturation.{u_1, u_2} {R : Type u_1} {S : Type u_2} [CommSemiring R]
--|    [CommSemiring S] [Algebra R S] (s : Subalgebra R S) (M : Submonoid S)
--|    (H : M ≤ s.toSubmonoid) : Subalgebra R S
--|   The saturation of a subalgebra `s` with respect to a submonoid `M` is the smallest subalgebra
--|   closed under division by `s`.
-- total

--| def Algebra.instCoeDepSubtypeMemSubalgebraAdjoinOfCoeAdjoinAux.{u_2, u_3} {A : Type u_2}
--|    {B : Type u_3} [CommSemiring A] [Semiring B] [Algebra A B] (s : Set B) (x : B)
--|    [Algebra.CoeAdjoinAux x s] : CoeDep B x ↥(Algebra.adjoin A s)
--|   Enables notation `xₖ : R[x₁, ..., xₙ]` instead of `(⟨xₖ, "membership proof"⟩ : R[x₁, ...,
--|   xₙ])`.
-- total

--| abbrev Algebra.adjoinCommSemiringOfComm.{uR, uA} (R : Type uR) {A : Type uA} [CommSemiring R]
--|    [Semiring A] [Algebra R A] {s : Set A} (hcomm : s.Pairwise Commute) :
--|    CommSemiring ↥(Algebra.adjoin R s)
--|   If all elements of `s : Set A` commute pairwise, then `adjoin R s` is a non-unital commutative
--|   semiring.
--|
--|   See note [reducible non-instances].
-- total

--| abbrev Algebra.adjoinCommRingOfComm.{uR, uA} (R : Type uR) {A : Type uA} [CommRing R]
--|    [Ring A] [Algebra R A] {s : Set A} (hcomm : s.Pairwise Commute) :
--|    CommRing ↥(Algebra.adjoin R s)
--|   If all elements of `s : Set A` commute pairwise, then `adjoin R s` is a commutative ring.
-- total

--| def Subsemiring.closureEquivAdjoinNat.{u_1} {R : Type u_1} [Semiring R] (s : Set R) :
--|    ↥(Subsemiring.closure s) ≃ₐ[ℕ] ↥(Algebra.adjoin ℕ s)
--|   The `ℕ`-algebra equivalence between `Subsemiring.closure s` and `Algebra.adjoin ℕ s` given by
--|   the identity map.
-- total

--| def Subring.closureEquivAdjoinInt.{u_1} {R : Type u_1} [Ring R] (s : Set R) :
--|    ↥(Subring.closure s) ≃ₐ[ℤ] ↥(Algebra.adjoin ℤ s)
--|   The `ℤ`-algebra equivalence between `Subring.closure s` and `Algebra.adjoin ℤ s` given by the
--|   identity map.
-- total

--| def Subalgebra.toNonUnitalSubalgebraOrderEmbedding.{uR, uA} {R : Type uR} {A : Type uA}
--|    [CommSemiring R] [Semiring A] [Algebra R A] :
--|    Subalgebra R A ↪o NonUnitalSubalgebra R A
--|   The forgetful map from subalgebras to non-unital subalgebras, as an order embedding.
-- total

/-! ## Tags of operations not declared in this module -/
