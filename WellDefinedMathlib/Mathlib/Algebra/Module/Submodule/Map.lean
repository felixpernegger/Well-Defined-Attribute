module

public import Mathlib.Algebra.Module.Submodule.Map
import all Mathlib.Algebra.Module.Submodule.Map
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import WellDefinedMathlib.Mathlib.Algebra.Group.Submonoid.Membership
public import WellDefinedMathlib.Mathlib.Data.Finset.Lattice.Fold
public import WellDefinedMathlib.Mathlib.Data.Finset.Prod
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.GroupTheory.Subgroup.Center
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.Module.Submodule.Map`

Mirror of `Mathlib.Algebra.Module.Submodule.Map` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Algebra.Module.Submodule.Map`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Submodule.map.{u_1, u_2, u_4, u_5} {R : Type u_1} {R₂ : Type u_2} {M : Type u_4}
--|    {M₂ : Type u_5} [Semiring R] [Semiring R₂] [AddCommMonoid M] [AddCommMonoid M₂]
--|    [Module R M] [Module R₂ M₂] {σ₁₂ : R →+* R₂} [RingHomSurjective σ₁₂]
--|    (f : M →ₛₗ[σ₁₂] M₂) (p : Submodule R M) : Submodule R₂ M₂
--|   The pushforward of a submodule `p ⊆ M` by `f : M → M₂`
-- total

--| def Submodule.equivMapOfInjective.{u_1, u_2, u_4, u_5} {R : Type u_1} {R₂ : Type u_2}
--|    {M : Type u_4} {M₂ : Type u_5} [Semiring R] [Semiring R₂] [AddCommMonoid M]
--|    [AddCommMonoid M₂] [Module R M] [Module R₂ M₂] {σ₁₂ : R →+* R₂} {σ₂₁ : R₂ →+* R}
--|    [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂] (f : M →ₛₗ[σ₁₂] M₂)
--|    (i : Function.Injective ⇑f) (p : Submodule R M) : ↥p ≃ₛₗ[σ₁₂] ↥(Submodule.map f p)
--|   The pushforward of a submodule by an injective linear map is linearly equivalent to the
--|   original submodule. See also `LinearEquiv.submoduleMap` for a computable version when `f` has
--|   an explicit inverse.
-- total

--| def Submodule.comap.{u_1, u_2, u_4, u_5} {R : Type u_1} {R₂ : Type u_2} {M : Type u_4}
--|    {M₂ : Type u_5} [Semiring R] [Semiring R₂] [AddCommMonoid M] [AddCommMonoid M₂]
--|    [Module R M] [Module R₂ M₂] {σ₁₂ : R →+* R₂} (f : M →ₛₗ[σ₁₂] M₂)
--|    (p : Submodule R₂ M₂) : Submodule R M
--|   The pullback of a submodule `p ⊆ M₂` along `f : M → M₂`
-- total

--| def Submodule.submoduleOf.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R]
--|    [AddCommMonoid M] [Module R M] (p q : Submodule R M) : Submodule R ↥q
--|   For any `R` submodules `p` and `q`, `p ⊓ q` as a submodule of `q`.
-- `p ⊓ q` as a submodule of `q`, for any `p`, `q`.
-- total

--| def Submodule.submoduleOfEquivOfLe.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R]
--|    [AddCommMonoid M] [Module R M] {p q : Submodule R M} (h : p ≤ q) :
--|    ↥(p.submoduleOf q) ≃ₗ[R] ↥p
--|   If `p ≤ q`, then `p` as a subgroup of `q` is isomorphic to `p`.
-- total

--| def Submodule.giMapComap.{u_1, u_2, u_4, u_5} {R : Type u_1} {R₂ : Type u_2}
--|    {M : Type u_4} {M₂ : Type u_5} [Semiring R] [Semiring R₂] [AddCommMonoid M]
--|    [AddCommMonoid M₂] [Module R M] [Module R₂ M₂] {σ₁₂ : R →+* R₂}
--|    [RingHomSurjective σ₁₂] {f : M →ₛₗ[σ₁₂] M₂} (hf : Function.Surjective ⇑f) :
--|    GaloisInsertion (Submodule.map f) (Submodule.comap f)
--|   `map f` and `comap f` form a `GaloisInsertion` when `f` is surjective.
-- total

--| def Submodule.gciMapComap.{u_1, u_2, u_4, u_5} {R : Type u_1} {R₂ : Type u_2}
--|    {M : Type u_4} {M₂ : Type u_5} [Semiring R] [Semiring R₂] [AddCommMonoid M]
--|    [AddCommMonoid M₂] [Module R M] [Module R₂ M₂] {σ₁₂ : R →+* R₂}
--|    [RingHomSurjective σ₁₂] {f : M →ₛₗ[σ₁₂] M₂} (hf : Function.Injective ⇑f) :
--|    GaloisCoinsertion (Submodule.map f) (Submodule.comap f)
--|   `map f` and `comap f` form a `GaloisCoinsertion` when `f` is injective.
-- total

--| def Submodule.orderIsoMapComapOfBijective.{u_1, u_2, u_4, u_5} {R : Type u_1}
--|    {R₂ : Type u_2} {M : Type u_4} {M₂ : Type u_5} [Semiring R] [Semiring R₂]
--|    [AddCommMonoid M] [AddCommMonoid M₂] [Module R M] [Module R₂ M₂] {σ₁₂ : R →+* R₂}
--|    [RingHomSurjective σ₁₂] (f : M →ₛₗ[σ₁₂] M₂) (hf : Function.Bijective ⇑f) :
--|    Submodule R M ≃o Submodule R₂ M₂
--|   A linear isomorphism induces an order isomorphism of submodules.
-- total

--| def Submodule.orderIsoMapComap.{u_1, u_2, u_4, u_5} {R : Type u_1} {R₂ : Type u_2}
--|    {M : Type u_4} {M₂ : Type u_5} [Semiring R] [Semiring R₂] [AddCommMonoid M]
--|    [AddCommMonoid M₂] [Module R M] [Module R₂ M₂] {σ₁₂ : R →+* R₂}
--|    [RingHomSurjective σ₁₂] {σ₂₁ : R₂ →+* R} [RingHomInvPair σ₁₂ σ₂₁]
--|    [RingHomInvPair σ₂₁ σ₁₂] (f : M ≃ₛₗ[σ₁₂] M₂) : Submodule R M ≃o Submodule R₂ M₂
--|   A linear isomorphism induces an order isomorphism of submodules.
-- total

--| def Submodule.comapSubtypeEquivOfLe.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R]
--|    [AddCommMonoid M] [Module R M] {p q : Submodule R M} (hpq : p ≤ q) :
--|    ↥(Submodule.comap q.subtype p) ≃ₗ[R] ↥p
--|   If `s ≤ t`, then we can view `s` as a submodule of `t` by taking the comap of `t.subtype`.
-- total

--| def Submodule.compatibleMaps.{u_7, u_8, u_9} {S : Type u_7} {N : Type u_8} {N₂ : Type u_9}
--|    [CommSemiring S] [AddCommMonoid N] [AddCommMonoid N₂] [Module S N] [Module S N₂]
--|    (pₗ : Submodule S N) (qₗ : Submodule S N₂) : Submodule S (N →ₗ[S] N₂)
--|   Given modules `M`, `M₂` over a commutative ring, together with submodules `p ⊆ M`, `q ⊆ M₂`,
--|   the set of maps $\{f ∈ Hom(M, M₂) | f(p) ⊆ q \}$ is a submodule of `Hom(M, M₂)`.
-- total

--| def LinearMap.submoduleComap.{u_1, u_2, u_4, u_5} {R : Type u_1} {R₂ : Type u_2}
--|    {M : Type u_4} {M₂ : Type u_5} [Semiring R] [Semiring R₂] [AddCommMonoid M]
--|    [AddCommMonoid M₂] [Module R M] [Module R₂ M₂] {σ₁₂ : R →+* R₂} (f : M →ₛₗ[σ₁₂] M₂)
--|    (q : Submodule R₂ M₂) : ↥(Submodule.comap f q) →ₛₗ[σ₁₂] ↥q
--|   The `LinearMap` from the preimage of a submodule to itself.
--|
--|   This is the linear version of `AddMonoidHom.addSubmonoidComap` and
--|   `AddMonoidHom.addSubgroupComap`.
-- total

--| def LinearMap.submoduleMap.{u_1, u_2, u_4, u_5} {R : Type u_1} {R₂ : Type u_2}
--|    {M : Type u_4} {M₂ : Type u_5} [Semiring R] [Semiring R₂] [AddCommMonoid M]
--|    [AddCommMonoid M₂] [Module R M] [Module R₂ M₂] {σ₁₂ : R →+* R₂}
--|    [RingHomSurjective σ₁₂] (f : M →ₛₗ[σ₁₂] M₂) (p : Submodule R M) :
--|    ↥p →ₛₗ[σ₁₂] ↥(Submodule.map f p)
--|   A linear map between two modules restricts to a linear map from any submodule p of the domain
--|   onto the image of that submodule.
--|
--|   This is the linear version of `AddMonoidHom.addSubmonoidMap` and
--|   `AddMonoidHom.addSubgroupMap`.
--|
--|   TODO: Consider making this an `abbrev`, dropping its API, and renaming to something like
--|   `restrictSubmodule`.
-- total

--| def LinearEquiv.submoduleMap.{u_1, u_2, u_4, u_5} {R : Type u_1} {R₂ : Type u_2}
--|    {M : Type u_4} {M₂ : Type u_5} [Semiring R] [Semiring R₂] [AddCommMonoid M]
--|    [AddCommMonoid M₂] {module_M : Module R M} {module_M₂ : Module R₂ M₂}
--|    {σ₁₂ : R →+* R₂} {σ₂₁ : R₂ →+* R} {re₁₂ : RingHomInvPair σ₁₂ σ₂₁}
--|    {re₂₁ : RingHomInvPair σ₂₁ σ₁₂} (e : M ≃ₛₗ[σ₁₂] M₂) (p : Submodule R M) :
--|    ↥p ≃ₛₗ[σ₁₂] ↥(Submodule.map (↑e) p)
--|   A linear equivalence of two modules restricts to a linear equivalence from any submodule `p`
--|   of the domain onto the image of that submodule.
--|
--|   This is the linear version of `AddEquiv.submonoidMap` and `AddEquiv.subgroupMap`.
--|
--|   This is `LinearEquiv.ofSubmodule'` but with `map` on the right instead of `comap` on the left.
-- total

/-! ## Tags of operations not declared in this module -/
