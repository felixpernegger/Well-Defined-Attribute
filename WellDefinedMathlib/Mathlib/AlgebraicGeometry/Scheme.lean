module

public import Mathlib.AlgebraicGeometry.Scheme
import all Mathlib.AlgebraicGeometry.Scheme
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Category.ModuleCat.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.CategoryTheory.Sites.Spaces
public import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
public import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.KrullDimension.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

/-!
# Well-definedness tags for `Mathlib.AlgebraicGeometry.Scheme`

Mirror of `Mathlib.AlgebraicGeometry.Scheme` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.AlgebraicGeometry.Scheme`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance AlgebraicGeometry.Scheme.instCoeSortType.{u_1} :
--|    CoeSort AlgebraicGeometry.Scheme (Type u_1)

--| abbrev AlgebraicGeometry.Scheme.Opens.{u_1} (X : AlgebraicGeometry.Scheme) : Type u_1
--|   The type of open sets of a scheme.
-- total

--| abbrev AlgebraicGeometry.Scheme.Hom.toLRSHom.{u} {X Y : AlgebraicGeometry.Scheme}
--|    (f : X.Hom Y) : X.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace
--|   Cast a morphism of schemes into morphisms of local ringed spaces.
-- total

--| def AlgebraicGeometry.Scheme.Hom.Simps.toLRSHom.{u} {X Y : AlgebraicGeometry.Scheme}
--|    (f : X.Hom Y) : X.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace
--|   See Note [custom simps projection]
-- skip: custom simps projection

--| instance AlgebraicGeometry.Scheme.instCategory.{u_1} :
--|    CategoryTheory.Category.{u_1, u_1 + 1} AlgebraicGeometry.Scheme

--| instance AlgebraicGeometry.Scheme.instCoeFunHomForallCarrierCarrierCommRingCat.{u}
--|    {X Y : AlgebraicGeometry.Scheme} : CoeFun (X ⟶ Y) fun x ↦ ↥X → ↥Y

--| abbrev AlgebraicGeometry.Scheme.sheaf.{u_1} (X : AlgebraicGeometry.Scheme) :
--|    TopCat.Sheaf CommRingCat ↑X.toPresheafedSpace
--|   The structure sheaf of a scheme.
-- total

--| instance AlgebraicGeometry.Scheme.instPreorderCarrierCarrierCommRingCat.{u}
--|    {X : AlgebraicGeometry.Scheme} : Preorder ↥X

--| abbrev AlgebraicGeometry.Scheme.Hom.app.{u} {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y)
--|    (U : Y.Opens) :
--|    Y.presheaf.obj (Opposite.op U) ⟶
--|      X.presheaf.obj (Opposite.op ((TopologicalSpace.Opens.map f.base).obj U))
--|   Given a morphism of schemes `f : X ⟶ Y`, and open `U ⊆ Y`, this is the induced map `Γ(Y, U) ⟶
--|   Γ(X, f ⁻¹ᵁ U)`.
--|
--|   This is treated as a suffix in lemma names.
-- total

--| abbrev AlgebraicGeometry.Scheme.Hom.appTop.{u} {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y) :
--|    Y.presheaf.obj (Opposite.op ⊤) ⟶ X.presheaf.obj (Opposite.op ⊤)
--|   Given a morphism of schemes `f : X ⟶ Y`, this is the induced map `Γ(Y, ⊤) ⟶ Γ(X, ⊤)`. This is
--|   treated as a suffix in lemma names.
-- total

--| def AlgebraicGeometry.Scheme.Hom.appLE.{u} {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y)
--|    (U : Y.Opens) (V : X.Opens) (e : V ≤ (TopologicalSpace.Opens.map f.base).obj U) :
--|    Y.presheaf.obj (Opposite.op U) ⟶ X.presheaf.obj (Opposite.op V)
--|   Given a morphism of schemes `f : X ⟶ Y`, and open sets `U ⊆ Y`, `V ⊆ f ⁻¹' U`, this is the
--|   induced map `Γ(Y, U) ⟶ Γ(X, V)`.
--|
--|   This is treated as a suffix in lemma names.
-- The proof argument `V ≤ f ⁻¹ᵁ U` guards it.
-- total

--| def AlgebraicGeometry.Scheme.Hom.stalkMap.{u} {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y)
--|    (x : ↥X) : Y.presheaf.stalk (f x) ⟶ X.presheaf.stalk x
--|   A morphism of schemes `f : X ⟶ Y` induces a local ring homomorphism from `Y.presheaf.stalk (f
--|   x)` to `X.presheaf.stalk x` for any `x : X`.
-- total

--| def AlgebraicGeometry.Scheme.forgetToLocallyRingedSpace.{u_1} :
--|    CategoryTheory.Functor AlgebraicGeometry.Scheme AlgebraicGeometry.LocallyRingedSpace
--|   The forgetful functor from `Scheme` to `LocallyRingedSpace`.
-- total

--| def AlgebraicGeometry.Scheme.fullyFaithfulForgetToLocallyRingedSpace.{u_1} :
--|    AlgebraicGeometry.Scheme.forgetToLocallyRingedSpace.FullyFaithful
--|   The forget functor `Scheme ⥤ LocallyRingedSpace` is fully faithful.
-- total

--| def AlgebraicGeometry.Scheme.forgetToTop.{u_1} :
--|    CategoryTheory.Functor AlgebraicGeometry.Scheme TopCat
--|   The forgetful functor from `Scheme` to `TopCat`.
-- total

--| def AlgebraicGeometry.Scheme.homeoOfIso.{u} {X Y : AlgebraicGeometry.Scheme} (e : X ≅ Y) :
--|    ↥X ≃ₜ ↥Y
--|   An isomorphism of schemes induces a homeomorphism of the underlying topological spaces.
-- total

--| def CategoryTheory.Iso.schemeIsoToHomeo.{u} {X Y : AlgebraicGeometry.Scheme} (e : X ≅ Y) :
--|    ↥X ≃ₜ ↥Y
--|   **Alias** of `AlgebraicGeometry.Scheme.homeoOfIso`.
--|
--|   ---
--|
--|   An isomorphism of schemes induces a homeomorphism of the underlying topological spaces.
-- total

--| def AlgebraicGeometry.Scheme.Hom.homeomorph.{u} {X Y : AlgebraicGeometry.Scheme}
--|    (f : X ⟶ Y) [CategoryTheory.IsIso f] : ↥X ≃ₜ ↥Y
--|   An isomorphism of schemes induces a homeomorphism of the underlying topological spaces.
-- total

--| instance AlgebraicGeometry.Scheme.hasCoeToTopCat.{u_1} : CoeOut AlgebraicGeometry.Scheme TopCat

--| def AlgebraicGeometry.Scheme.forgetToTop_obj_eq_coe.{u_1} (X : AlgebraicGeometry.Scheme) :
--|    Prop
--|   forgetful functor to `TopCat` is the same as coercion
-- skip: unification hint (meta)

--| def AlgebraicGeometry.Scheme.forget.{u} :
--|    CategoryTheory.Functor AlgebraicGeometry.Scheme (Type u)
--|   The forgetful functor from `Scheme` to `Type`.
-- total

--| def AlgebraicGeometry.Scheme.forget_obj_eq_coe.{u_1} (X : AlgebraicGeometry.Scheme) : Prop
--|   forgetful functor to `Scheme` is the same as coercion
-- skip: unification hint (meta)

--| def AlgebraicGeometry.Scheme.Hom.copyBase.{u_1} {X Y : AlgebraicGeometry.Scheme}
--|    (f : X.Hom Y) (g : ↥X → ↥Y) (h : ⇑f = g) : X ⟶ Y
--|   Copies a morphism with a different underlying map
-- The proof argument `f.base = g` guards it.
-- total

--| def AlgebraicGeometry.Spec.{u_1} (R : CommRingCat) : AlgebraicGeometry.Scheme
--|   The spectrum of a commutative ring, as a scheme.
-- total

--| def AlgebraicGeometry.Spec.map.{u_1} {R S : CommRingCat} (f : R ⟶ S) :
--|    AlgebraicGeometry.Spec S ⟶ AlgebraicGeometry.Spec R
--|   The induced map of a ring homomorphism on the ring spectra, as a morphism of schemes.
-- total

--| abbrev AlgebraicGeometry.Spec.algebraMap.{u} (R : Type u) [CommRing R] (A : Type u)
--|    [CommRing A] [Algebra R A] : AlgebraicGeometry.Spec ↧A ⟶ AlgebraicGeometry.Spec ↧R
--|   The map of `Spec` functors induced by an `algebraMap`.
-- total

--| def AlgebraicGeometry.Scheme.Spec.{u_1} :
--|    CategoryTheory.Functor CommRingCatᵒᵖ AlgebraicGeometry.Scheme
--|   The spectrum, as a contravariant functor from commutative rings to schemes.
-- total

--| def AlgebraicGeometry.specOrderIsoPrimeSpectrum.{u_1} (R : CommRingCat) :
--|    ↥(AlgebraicGeometry.Spec R) ≃o (PrimeSpectrum ↑R)ᵒᵈ
--|   `Spec R` with the specialization order is order isomorphic to the dual of the prime spectrum
--|   of `R`.
-- total

--| def AlgebraicGeometry.primeSpectrumOrderIsoSpec.{u} (R : Type u) [CommRing R] :
--|    PrimeSpectrum R ≃o (↥(AlgebraicGeometry.Spec ↧R))ᵒᵈ
--|   `PrimeSpectrum R` with the inclusion order is order isomorphic to the dual of `Spec R`.
-- total

--| def AlgebraicGeometry.Scheme.empty.{u_1} : AlgebraicGeometry.Scheme
--|   The empty scheme.
-- total

--| instance AlgebraicGeometry.Scheme.instEmptyCollection.{u_1} :
--|    EmptyCollection AlgebraicGeometry.Scheme

--| def AlgebraicGeometry.Scheme.Γ.{u_1} :
--|    CategoryTheory.Functor AlgebraicGeometry.Schemeᵒᵖ CommRingCat
--|   The global sections as a functor. For the global section themselves, use `Γ(X, ⊤)` instead.
-- total

--| def AlgebraicGeometry.Scheme.SpecΓIdentity.{u_1} :
--|    AlgebraicGeometry.Scheme.Spec.rightOp.comp AlgebraicGeometry.Scheme.Γ ≅
--|      CategoryTheory.Functor.id CommRingCat
--|   The counit (`SpecΓIdentity.inv.op`) of the adjunction `Γ ⊣ Spec` as a natural isomorphism.
--|   This is almost never needed in practical use cases. Use `ΓSpecIso` instead.
-- total

--| def AlgebraicGeometry.Scheme.ΓSpecIso.{u} (R : CommRingCat) :
--|    (AlgebraicGeometry.Spec R).presheaf.obj (Opposite.op ⊤) ≅ R
--|   The global sections of `Spec R` is isomorphic to `R`.
-- total

--| instance AlgebraicGeometry.Scheme.instUniqueCarrierCarrierCommRingCatSpecOf.{u_1}
--|    {K : Type u_1} [Field K] : Unique ↥(AlgebraicGeometry.Spec ↧K)

--| def AlgebraicGeometry.Scheme.basicOpen.{u_1} (X : AlgebraicGeometry.Scheme) {U : X.Opens}
--|    (f : ↑(X.presheaf.obj (Opposite.op U))) : X.Opens
--|   The subset of the underlying space where the given section does not vanish.
-- total

--| instance AlgebraicGeometry.Scheme.algebra_section_section_basicOpen.{u_1}
--|    {X : AlgebraicGeometry.Scheme} {U : X.Opens}
--|    (f : ↑(X.presheaf.obj (Opposite.op U))) :
--|    Algebra ↑(X.presheaf.obj (Opposite.op U))
--|      ↑(X.presheaf.obj (Opposite.op (X.basicOpen f)))

--| def AlgebraicGeometry.Scheme.zeroLocus.{u} (X : AlgebraicGeometry.Scheme) {U : X.Opens}
--|    (s : Set ↑(X.presheaf.obj (Opposite.op U))) : Set ↥X
--|   The zero locus of a set of sections `s` over an open set `U` is the closed set consisting of
--|   the complement of `U` and of all points of `U`, where all elements of `f` vanish.
-- total

--| def AlgebraicGeometry.Scheme.Hom.arrowStalkMapIsoOfEq.{u} {X Y : AlgebraicGeometry.Scheme}
--|    (f : X ⟶ Y) {x y : ↥X} (h : x = y) :
--|    CategoryTheory.Arrow.mk (AlgebraicGeometry.Scheme.Hom.stalkMap f x) ≅
--|      CategoryTheory.Arrow.mk (AlgebraicGeometry.Scheme.Hom.stalkMap f y)
--|   If `x = y`, the stalk maps are isomorphic.
-- total

/-! ## Tags of operations not declared in this module -/
