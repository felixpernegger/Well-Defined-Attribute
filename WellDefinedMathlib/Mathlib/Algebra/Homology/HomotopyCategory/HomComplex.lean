module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Equiv
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
public import WellDefinedMathlib.Mathlib.Algebra.Category.ModuleCat.Basic
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import WellDefinedMathlib.Mathlib.Algebra.Homology.HomologicalComplex
public import WellDefinedMathlib.Mathlib.Data.DFinsupp.Defs
public import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Span.Defs

/-!
# Well-definedness tags for `Mathlib.Algebra.Homology.HomotopyCategory.HomComplex`

Mirror of `Mathlib.Algebra.Homology.HomotopyCategory.HomComplex` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Algebra.Homology.HomotopyCategory.HomComplex`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def CochainComplex.HomComplex.Cochain.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    (F G : CochainComplex C ℤ) (n : ℤ) : Type v
--|   A cochain of degree `n : ℤ` between two cochain complexes `F` and `G` consists of a family of
--|   morphisms `F.X p ⟶ G.X q` whenever `p + n = q`, i.e. for all triplets in `HomComplex.Triplet
--|   n`.
-- total

--| instance CochainComplex.HomComplex.Cochain.instModuleOfLinear.{u_1, u_2, u_3} {C : Type u_3}
--|    [CategoryTheory.Category.{u_2, u_3} C] [CategoryTheory.Preadditive C] {R : Type u_1}
--|    [Ring R] [CategoryTheory.Linear R C] (F G : CochainComplex C ℤ) (n : ℤ) :
--|    Module R (CochainComplex.HomComplex.Cochain F G n)

--| instance CochainComplex.HomComplex.Cochain.instSMulOfLinear.{u_1, u_2, u_3} {C : Type u_3}
--|    [CategoryTheory.Category.{u_2, u_3} C] [CategoryTheory.Preadditive C] {R : Type u_1}
--|    [Ring R] [CategoryTheory.Linear R C] (F G : CochainComplex C ℤ) (n : ℤ) :
--|    SMul R (CochainComplex.HomComplex.Cochain F G n)

--| instance CochainComplex.HomComplex.Cochain.instAddCommGroup.{u_1, u_2} {C : Type u_2}
--|    [CategoryTheory.Category.{u_1, u_2} C] [CategoryTheory.Preadditive C]
--|    (F G : CochainComplex C ℤ) (n : ℤ) :
--|    AddCommGroup (CochainComplex.HomComplex.Cochain F G n)

--| def CochainComplex.HomComplex.Cochain.mk.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    {F G : CochainComplex C ℤ} {n : ℤ} (v : (p q : ℤ) → p + n = q → (F.X p ⟶ G.X q)) :
--|    CochainComplex.HomComplex.Cochain F G n
--|   A practical constructor for cochains.
-- total

--| def CochainComplex.HomComplex.Cochain.v.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    {F G : CochainComplex C ℤ} {n : ℤ} (γ : CochainComplex.HomComplex.Cochain F G n)
--|    (p q : ℤ) (hpq : p + n = q) : F.X p ⟶ G.X q
--|   The value of a cochain on a triplet `⟨p, q, hpq⟩`.
-- total

--| def CochainComplex.HomComplex.Cochain.ofHoms.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    {F G : CochainComplex C ℤ} (ψ : (p : ℤ) → F.X p ⟶ G.X p) :
--|    CochainComplex.HomComplex.Cochain F G 0
--|   A cochain of degree `0` from `F` to `G` can be constructed from a family of morphisms `F.X p ⟶
--|   G.X p` for all `p : ℤ`.
-- total

--| def CochainComplex.HomComplex.Cochain.ofHom.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    {F G : CochainComplex C ℤ} (φ : F ⟶ G) : CochainComplex.HomComplex.Cochain F G 0
--|   The `0`-cochain attached to a morphism of cochain complexes.
-- total

--| def CochainComplex.HomComplex.Cochain.ofHomotopy.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    {F G : CochainComplex C ℤ} {φ₁ φ₂ : F ⟶ G} (ho : Homotopy φ₁ φ₂) :
--|    CochainComplex.HomComplex.Cochain F G (-1)
--|   The cochain of degree `-1` given by a homotopy between two morphisms of complexes.
-- total

--| def CochainComplex.HomComplex.Cochain.comp.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    {F G K : CochainComplex C ℤ} {n₁ n₂ n₁₂ : ℤ}
--|    (z₁ : CochainComplex.HomComplex.Cochain F G n₁)
--|    (z₂ : CochainComplex.HomComplex.Cochain G K n₂) (h : n₁ + n₂ = n₁₂) :
--|    CochainComplex.HomComplex.Cochain F K n₁₂
--|   The composition of cochains.
-- total

--| def CochainComplex.HomComplex.Cochain.diff.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    (K : CochainComplex C ℤ) : CochainComplex.HomComplex.Cochain K K 1
--|   The differential on a cochain complex, as a cochain of degree `1`.
-- total

--| def CochainComplex.HomComplex.δ.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C]
--|    [CategoryTheory.Preadditive C] {F G : CochainComplex C ℤ} (n m : ℤ)
--|    (z : CochainComplex.HomComplex.Cochain F G n) :
--|    CochainComplex.HomComplex.Cochain F G m
--|   The differential on the complex of morphisms between cochain complexes.
-- The differential `d n m` of `HomComplex F G`; `0` for `n + 1 ≠ m` (`δ_shape`) is the
-- honest component off the shape, as `C.d i j` of a complex.
-- total

--| def CochainComplex.HomComplex.δ_hom.{v, u, u_1} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C] (R : Type u_1)
--|    [Ring R] [CategoryTheory.Linear R C] (F G : CochainComplex C ℤ) (n m : ℤ) :
--|    CochainComplex.HomComplex.Cochain F G n →ₗ[R]
--|      CochainComplex.HomComplex.Cochain F G m
--|   The differential on the complex of morphisms between cochain complexes, as a linear map.
-- `δ` as a linear map; `0` off the shape is honest.
-- total

--| def CochainComplex.HomComplex.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C]
--|    [CategoryTheory.Preadditive C] (F G : CochainComplex C ℤ) :
--|    CochainComplex AddCommGrpCat ℤ
--|   The cochain complex of homomorphisms between two cochain complexes `F` and `G`. In degree `n :
--|   ℤ`, it consists of the abelian group `HomComplex.Cochain F G n`.
-- total

--| def CochainComplex.HomComplex.cocycle.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    (F G : CochainComplex C ℤ) (n : ℤ) :
--|    AddSubgroup (CochainComplex.HomComplex.Cochain F G n)
--|   The subgroup of cocycles in `Cochain F G n`.
-- total

--| def CochainComplex.HomComplex.Cocycle.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    (F G : CochainComplex C ℤ) (n : ℤ) : Type v
--|   The type of `n`-cocycles, as a subtype of `Cochain F G n`.
-- total

--| instance CochainComplex.HomComplex.Cocycle.instCoeCochain.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    {F G : CochainComplex C ℤ} {n : ℤ} :
--|    Coe (CochainComplex.HomComplex.Cocycle F G n)
--|      (CochainComplex.HomComplex.Cochain F G n)

--| instance CochainComplex.HomComplex.Cocycle.instSMul.{v, u, u_1} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C] {R : Type u_1}
--|    [Ring R] [CategoryTheory.Linear R C] {F G : CochainComplex C ℤ} {n : ℤ} :
--|    SMul R (CochainComplex.HomComplex.Cocycle F G n)

--| instance CochainComplex.HomComplex.Cocycle.instAddCommGroup.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    (F G : CochainComplex C ℤ) (n : ℤ) :
--|    AddCommGroup (CochainComplex.HomComplex.Cocycle F G n)

--| instance CochainComplex.HomComplex.Cocycle.instModule.{v, u, u_1} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C] {R : Type u_1}
--|    [Ring R] [CategoryTheory.Linear R C] {F G : CochainComplex C ℤ} {n : ℤ} :
--|    Module R (CochainComplex.HomComplex.Cocycle F G n)

--| def CochainComplex.HomComplex.Cocycle.mk.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    {F G : CochainComplex C ℤ} {n : ℤ} (z : CochainComplex.HomComplex.Cochain F G n)
--|    (m : ℤ) (hnm : n + 1 = m) (h : CochainComplex.HomComplex.δ n m z = 0) :
--|    CochainComplex.HomComplex.Cocycle F G n
--|   Constructor for `Cocycle F G n`, taking as inputs `z : Cochain F G n`, an integer `m : ℤ` such
--|   that `n + 1 = m`, and the relation `δ n m z = 0`.
-- total

--| def CochainComplex.HomComplex.Cocycle.ofHom.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    {F G : CochainComplex C ℤ} (φ : F ⟶ G) : CochainComplex.HomComplex.Cocycle F G 0
--|   The `0`-cocycle associated to a morphism in `CochainComplex C ℤ`.
-- total

--| def CochainComplex.HomComplex.Cocycle.homOf.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    {F G : CochainComplex C ℤ} (z : CochainComplex.HomComplex.Cocycle F G 0) : F ⟶ G
--|   The morphism in `CochainComplex C ℤ` associated to a `0`-cocycle.
-- total

--| def CochainComplex.HomComplex.Cocycle.equivHom.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    (F G : CochainComplex C ℤ) : (F ⟶ G) ≃+ CochainComplex.HomComplex.Cocycle F G 0
--|   The additive equivalence between morphisms in `CochainComplex C ℤ` and `0`-cocycles.
-- total

--| def CochainComplex.HomComplex.Cocycle.diff.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    (K : CochainComplex C ℤ) : CochainComplex.HomComplex.Cocycle K K 1
--|   The `1`-cocycle given by the differential on a cochain complex.
-- total

--| def CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    (K L : CochainComplex C ℤ) (n : ℤ) :
--|    CochainComplex.HomComplex.Cocycle K L n →+ CochainComplex.HomComplex.Cochain K L n
--|   The inclusion `Cocycle K L n →+ Cochain K L n`.
-- total

--| def CochainComplex.HomComplex.Cocycle.isKernel.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    (K L : CochainComplex C ℤ) (n m : ℤ) (hm : n + 1 = m) :
--|    CategoryTheory.Limits.IsLimit
--|      (CategoryTheory.Limits.KernelFork.ofι
--|        (AddCommGrpCat.ofHom
--|          (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom K L n))
--|        ⋯)
--|   `Cocycle K L n` is the kernel of the differential on `HomComplex K L`.
-- total

--| def CochainComplex.HomComplex.Cocycle.precomp.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    {F G K : CochainComplex C ℤ} {n : ℤ} (z : CochainComplex.HomComplex.Cocycle G K n)
--|    (f : F ⟶ G) : CochainComplex.HomComplex.Cocycle F K n
--|   The precomposition of a cocycle with a morphism of cochain complexes.
-- total

--| def CochainComplex.HomComplex.Cocycle.postcomp.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    {F G K : CochainComplex C ℤ} {n : ℤ} (z : CochainComplex.HomComplex.Cocycle F G n)
--|    (f : G ⟶ K) : CochainComplex.HomComplex.Cocycle F K n
--|   The postcomposition of a cocycle with a morphism of cochain complexes.
-- total

--| def CochainComplex.HomComplex.Cochain.equivHomotopy.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    {F G : CochainComplex C ℤ} (φ₁ φ₂ : F ⟶ G) :
--|    Homotopy φ₁ φ₂ ≃
--|      { z //
--|        CochainComplex.HomComplex.Cochain.ofHom φ₁ =
--|          CochainComplex.HomComplex.δ (-1) 0 z +
--|            CochainComplex.HomComplex.Cochain.ofHom φ₂ }
--|   Given two morphisms of complexes `φ₁ φ₂ : F ⟶ G`, the datum of a homotopy between `φ₁` and
--|   `φ₂` is equivalent to the datum of a `1`-cochain `z` such that `δ (-1) 0 z` is the difference
--|   of the zero cochains associated to `φ₂` and `φ₁`.
-- total

--| def CochainComplex.HomComplex.Cochain.single.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    {K L : CochainComplex C ℤ} {p q : ℤ} (f : K.X p ⟶ L.X q) (n : ℤ) :
--|    CochainComplex.HomComplex.Cochain K L n
--|   The cochain in `Cochain K L n` that is given by a single morphism `K.X p ⟶ L.X q` and is zero
--|   otherwise. (As we do not check that `p + n = q`, this will be the zero cochain when `p + n ≠
--|   q`.)
-- Documented zero cochain when `p + n ≠ q`: the
-- cochain with the single component `f` at `(p, q)`, extended by zero (as `ιTotalOrZero`).
-- total

--| def CochainComplex.HomComplex.Cochain.map.{v, u, v_1, u_2} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
--|    {K L : CochainComplex C ℤ} {n : ℤ} {D : Type u_2}
--|    [CategoryTheory.Category.{v_1, u_2} D] [CategoryTheory.Preadditive D]
--|    (z : CochainComplex.HomComplex.Cochain K L n) (Φ : CategoryTheory.Functor C D)
--|    [Φ.Additive] :
--|    CochainComplex.HomComplex.Cochain
--|      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
--|      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) n
--|   If `Φ : C ⥤ D` is an additive functor, a cochain `z : Cochain K L n` between cochain complexes
--|   in `C` can be mapped to a cochain between the cochain complexes in `D` obtained by applying
--|   the functor `Φ.mapHomologicalComplex _ : CochainComplex C ℤ ⥤ CochainComplex D ℤ`.
-- total

/-! ## Tags of operations not declared in this module -/
