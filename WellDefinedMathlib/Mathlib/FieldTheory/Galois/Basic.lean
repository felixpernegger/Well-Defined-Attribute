module

public import Mathlib.FieldTheory.Galois.Basic
import all Mathlib.FieldTheory.Galois.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
public import WellDefinedMathlib.Mathlib.Combinatorics.Matroid.Circuit
public import WellDefinedMathlib.Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import WellDefinedMathlib.Mathlib.FieldTheory.Minpoly.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.AlgebraicIndependent.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Well-definedness tags for `Mathlib.FieldTheory.Galois.Basic`

Mirror of `Mathlib.FieldTheory.Galois.Basic` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.FieldTheory.Galois.Basic`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def FixedPoints.intermediateField.{u_1, u_2, u_3} {F : Type u_1} [Field F] {E : Type u_2}
--|    [Field E] [Algebra F E] (M : Type u_3) [Monoid M] [MulSemiringAction M E]
--|    [SMulCommClass M F E] : IntermediateField F E
--|   The intermediate field of fixed points fixed by a monoid action that commutes with the
--|   `F`-action on `E`.
-- total

--| def IntermediateField.fixedField.{u_1, u_2} {F : Type u_1} [Field F] {E : Type u_2}
--|    [Field E] [Algebra F E] (H : Subgroup Gal(E/F)) : IntermediateField F E
--|   The intermediate field fixed by a subgroup.
-- total

--| def IntermediateField.fixingSubgroup.{u_1, u_2} {F : Type u_1} [Field F] {E : Type u_2}
--|    [Field E] [Algebra F E] (K : IntermediateField F E) : Subgroup Gal(E/F)
--|   The subgroup fixing an intermediate field.
-- total

--| def IntermediateField.fixingSubgroupEquiv.{u_1, u_2} {F : Type u_1} [Field F]
--|    {E : Type u_2} [Field E] [Algebra F E] (K : IntermediateField F E) :
--|    ↥K.fixingSubgroup ≃* Gal(E/↥K)
--|   The fixing subgroup of `K : IntermediateField F E` is isomorphic to `Gal(E/K)`.
-- total

--| def IntermediateField.subgroupEquivAlgEquiv.{u_1, u_2} {F : Type u_1} [Field F]
--|    {E : Type u_2} [Field E] [Algebra F E] [FiniteDimensional F E]
--|    (H : Subgroup Gal(E/F)) : ↥H ≃* Gal(E/↥(IntermediateField.fixedField H))
--|   A subgroup is isomorphic to the Galois group of its fixed field.
-- total

--| instance IntermediateField.fixedField.smul.{u_1, u_2} {F : Type u_1} [Field F] {E : Type u_2}
--|    [Field E] [Algebra F E] (K : IntermediateField F E) :
--|    SMul ↥K ↥(IntermediateField.fixedField K.fixingSubgroup)

--| instance IntermediateField.fixedField.algebra.{u_1, u_2} {F : Type u_1} [Field F]
--|    {E : Type u_2} [Field E] [Algebra F E] (K : IntermediateField F E) :
--|    Algebra ↥K ↥(IntermediateField.fixedField K.fixingSubgroup)

--| def IsGalois.intermediateFieldEquivSubgroup.{u_1, u_2} {F : Type u_1} [Field F]
--|    {E : Type u_2} [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] :
--|    IntermediateField F E ≃o (Subgroup Gal(E/F))ᵒᵈ
--|   The Galois correspondence from intermediate fields to subgroups.
-- total

--| def IsGalois.galoisInsertionIntermediateFieldSubgroup.{u_1, u_2} {F : Type u_1} [Field F]
--|    {E : Type u_2} [Field E] [Algebra F E] [FiniteDimensional F E] :
--|    GaloisInsertion (⇑OrderDual.toDual ∘ IntermediateField.fixingSubgroup)
--|      (IntermediateField.fixedField ∘ ⇑OrderDual.toDual)
--|   The Galois correspondence as a `GaloisInsertion`.
-- total

--| def IsGalois.galoisCoinsertionIntermediateFieldSubgroup.{u_1, u_2} {F : Type u_1}
--|    [Field F] {E : Type u_2} [Field E] [Algebra F E] [FiniteDimensional F E]
--|    [IsGalois F E] :
--|    GaloisCoinsertion (⇑OrderDual.toDual ∘ IntermediateField.fixingSubgroup)
--|      (IntermediateField.fixedField ∘ ⇑OrderDual.toDual)
--|   The Galois correspondence as a `GaloisCoinsertion`.
-- total

--| def IsGalois.normalAutEquivQuotient.{u_3, u_4} {K : Type u_3} {L : Type u_4} [Field K]
--|    [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
--|    (H : Subgroup Gal(L/K)) [H.Normal] :
--|    Gal(L/K) ⧸ H ≃* Gal(↥(IntermediateField.fixedField H)/K)
--|   If `H` is a normal Subgroup of `Gal(L / K)`, then `Gal(fixedField H / K)` is isomorphic to
--|   `Gal(L / K) ⧸ H`.
-- total

--| def IntermediateField.restrictRestrictAlgEquivMapHom.{u_1, u_2, u_3, u_4} (F : Type u_1)
--|    (K : Type u_2) (L : Type u_3) (E : Type u_4) [Field F] [Field K] [Field L] [Field E]
--|    [Algebra F K] [Algebra F L] [Algebra F E] [Algebra K E] [Algebra L E]
--|    [IsScalarTower F K E] [IsScalarTower F L E] [Normal F K] : Gal(E/L) →* Gal(K/F)
--|   The map from the `Gal(E/L)` to `Gal(K/F)` where `E/L/F` and `E/K/F` are two towers of
--|   extensions induced by the restriction to `K`. Note that we do require `K/F` to be normal but
--|   not `E/L`. If this is the case (and everything is finite dimensional) and `K ∩ L = F` then
--|   this map is surjective, see `IntermediateField.restrictRestrictMapHom_surjective`. This map is
--|   injective if the compositum of `K` and `L` is `E`, see
--|   `IntermediateField.restrictRestrictAlgEquivMapHom_injective`.
-- total

--| def IntermediateField.restrictNormalHomSupProd.{u_1, u_2} {F : Type u_1} [Field F]
--|    {E : Type u_2} [Field E] [Algebra F E] (K L : IntermediateField F E) [Normal F ↥K]
--|    [Normal F ↥L] : Gal(↥(K ⊔ L)/F) →* Gal(↥K/F) × Gal(↥L/F)
--|   The restriction homomorphism embedding the automorphism group of a compositum `K ⊔ L` into the
--|   product of the automorphism groups of two normal factors `K` and `L`, `σ ↦ (σ|_K, σ|_L)`.
-- total

/-! ## Tags of operations not declared in this module -/
