module

public import Mathlib.Algebra.Homology.HomologicalComplex
import all Mathlib.Algebra.Homology.HomologicalComplex
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.CategoryTheory.Limits.Shapes.Products
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Data.Finset.Lattice.Fold
public import WellDefinedMathlib.Mathlib.Data.Finset.Union
public import WellDefinedMathlib.Mathlib.Data.Fintype.Card
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas

/-!
# Well-definedness tags for `Mathlib.Algebra.Homology.HomologicalComplex`

Mirror of `Mathlib.Algebra.Homology.HomologicalComplex` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Algebra.Homology.HomologicalComplex`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def HomologicalComplex.XIsoOfEq.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} (K : HomologicalComplex V c) {p q : ι} (h : p = q) :
--|    K.X p ≅ K.X q
--|   The obvious isomorphism `K.X p ≅ K.X q` when `p = q`.
-- total

--| abbrev ChainComplex.{v, u, u_2} (V : Type u) [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] (α : Type u_2)
--|    [AddRightCancelSemigroup α] [One α] : Type (max (max u_2 u) v)
--|   An `α`-indexed chain complex is a `HomologicalComplex` in which `d i j ≠ 0` only if `j + 1 =
--|   i`.
-- total

--| abbrev CochainComplex.{v, u, u_2} (V : Type u) [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] (α : Type u_2)
--|    [AddRightCancelSemigroup α] [One α] : Type (max (max u_2 u) v)
--|   An `α`-indexed cochain complex is a `HomologicalComplex` in which `d i j ≠ 0` only if `i + 1 =
--|   j`.
-- total

--| def HomologicalComplex.id.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} (A : HomologicalComplex V c) : A.Hom A
--|   Identity chain map.
-- total

--| def HomologicalComplex.comp.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} (A B C : HomologicalComplex V c) (φ : A.Hom B) (ψ : B.Hom C) :
--|    A.Hom C
--|   Composition of chain maps.
-- total

--| instance HomologicalComplex.instCategory.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} :
--|    CategoryTheory.Category.{max u_1 v, max (max u_1 u) v} (HomologicalComplex V c)

--| instance HomologicalComplex.instZeroHom.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} (X Y : HomologicalComplex V c) : Zero (X ⟶ Y)

--| instance HomologicalComplex.instHasZeroMorphisms.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} :
--|    CategoryTheory.Limits.HasZeroMorphisms (HomologicalComplex V c)

--| def HomologicalComplex.zero.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} [CategoryTheory.Limits.HasZeroObject V] :
--|    HomologicalComplex V c
--|   The zero complex
-- total

--| def HomologicalComplex.eval.{v, u, u_1} {ι : Type u_1} (V : Type u)
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    (c : ComplexShape ι) (i : ι) : CategoryTheory.Functor (HomologicalComplex V c) V
--|   The functor picking out the `i`-th object of a complex.
-- total

--| def HomologicalComplex.forget.{v, u, u_1} {ι : Type u_1} (V : Type u)
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    (c : ComplexShape ι) :
--|    CategoryTheory.Functor (HomologicalComplex V c) (CategoryTheory.GradedObject ι V)
--|   The functor forgetting the differential in a complex, obtaining a graded object.
-- total

--| def HomologicalComplex.forgetEval.{v, u, u_1} {ι : Type u_1} (V : Type u)
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    (c : ComplexShape ι) (i : ι) :
--|    (HomologicalComplex.forget V c).comp (CategoryTheory.GradedObject.eval i) ≅
--|      HomologicalComplex.eval V c i
--|   Forgetting the differentials than picking out the `i`-th object is the same as just picking
--|   out the `i`-th object.
-- total

--| def HomologicalComplex.dNatTrans.{v, u, u_1} {ι : Type u_1} (V : Type u)
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    (c : ComplexShape ι) (i j : ι) :
--|    HomologicalComplex.eval V c i ⟶ HomologicalComplex.eval V c j
--|   The differential as a natural transformation between `eval`.
-- total

--| abbrev HomologicalComplex.xPrev.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} (C : HomologicalComplex V c) (j : ι) : V
--|   Either `C.X i`, if there is some `i` with `c.Rel i j`, or `C.X j`.
-- `C.X (c.prev j)`; at the boundary it is the documented stand-in `C.X j`, which only serves as
-- the source of the zero map `dTo j` (no zero object is assumed in `V`).
-- total

--| def HomologicalComplex.xPrevIso.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} (C : HomologicalComplex V c) {i j : ι} (r : c.Rel i j) :
--|    C.xPrev j ≅ C.X i
--|   If `c.Rel i j`, then `C.xPrev j` is isomorphic to `C.X i`.
-- total

--| def HomologicalComplex.xPrevIsoSelf.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} (C : HomologicalComplex V c) {j : ι}
--|    (h : ¬c.Rel (c.prev j) j) : C.xPrev j ≅ C.X j
--|   If there is no `i` so `c.Rel i j`, then `C.xPrev j` is isomorphic to `C.X j`.
-- total

--| abbrev HomologicalComplex.xNext.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} (C : HomologicalComplex V c) (i : ι) : V
--|   Either `C.X j`, if there is some `j` with `c.rel i j`, or `C.X i`.
-- `C.X (c.next i)`; at the boundary it is the documented stand-in `C.X i`, which only serves as
-- the target of the zero map `dFrom i` (no zero object is assumed in `V`).
-- total

--| def HomologicalComplex.xNextIso.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} (C : HomologicalComplex V c) {i j : ι} (r : c.Rel i j) :
--|    C.xNext i ≅ C.X j
--|   If `c.Rel i j`, then `C.xNext i` is isomorphic to `C.X j`.
-- total

--| def HomologicalComplex.xNextIsoSelf.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} (C : HomologicalComplex V c) {i : ι}
--|    (h : ¬c.Rel i (c.next i)) : C.xNext i ≅ C.X i
--|   If there is no `j` so `c.Rel i j`, then `C.xNext i` is isomorphic to `C.X i`.
-- total

--| abbrev HomologicalComplex.dTo.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} (C : HomologicalComplex V c) (j : ι) : C.xPrev j ⟶ C.X j
--|   The differential mapping into `C.X j`, or zero if there isn't one.
-- "The differential mapping into `C.X j`, or zero if there isn't one": the zero map is the
-- honest incoming differential of a complex extended by zero (as `C.d i j = 0` off the shape),
-- and homotopies (`prevD`) rely on it at the boundary.
-- total

--| abbrev HomologicalComplex.dFrom.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} (C : HomologicalComplex V c) (i : ι) : C.X i ⟶ C.xNext i
--|   The differential mapping out of `C.X i`, or zero if there isn't one.
-- "The differential mapping out of `C.X i`, or zero if there isn't one": the zero map is the
-- honest outgoing differential of a complex extended by zero (as `C.d i j = 0` off the shape),
-- and homotopies (`dNext`) rely on it at the boundary.
-- total

--| def HomologicalComplex.Hom.isoApp.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} {C₁ C₂ : HomologicalComplex V c} (f : C₁ ≅ C₂) (i : ι) :
--|    C₁.X i ≅ C₂.X i
--|   The `i`-th component of an isomorphism of chain complexes.
-- total

--| def HomologicalComplex.Hom.isoOfComponents.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} {C₁ C₂ : HomologicalComplex V c}
--|    (f : (i : ι) → C₁.X i ≅ C₂.X i)
--|    (hf :
--|      ∀ (i j : ι),
--|        c.Rel i j →
--|          CategoryTheory.CategoryStruct.comp (f i).hom (C₂.d i j) =
--|            CategoryTheory.CategoryStruct.comp (C₁.d i j) (f j).hom := by
--|      cat_disch) :
--|    C₁ ≅ C₂
--|   Construct an isomorphism of chain complexes from isomorphism of the objects which commute with
--|   the differentials.
-- total

--| abbrev HomologicalComplex.Hom.prev.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} {C₁ C₂ : HomologicalComplex V c} (f : C₁.Hom C₂) (j : ι) :
--|    C₁.xPrev j ⟶ C₂.xPrev j
--|   `f.prev j` is `f.f i` if there is some `r i j`, and `f.f j` otherwise.
-- `f.f (c.prev j)`, the component of `f` on `xPrev j` (see `xPrev`).
-- total

--| abbrev HomologicalComplex.Hom.next.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} {C₁ C₂ : HomologicalComplex V c} (f : C₁.Hom C₂) (i : ι) :
--|    C₁.xNext i ⟶ C₂.xNext i
--|   `f.next i` is `f.f j` if there is some `r i j`, and `f.f j` otherwise.
-- `f.f (c.next i)`, the component of `f` on `xNext i` (see `xNext`).
-- total

--| def HomologicalComplex.Hom.sqFrom.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} {C₁ C₂ : HomologicalComplex V c} (f : C₁.Hom C₂) (i : ι) :
--|    CategoryTheory.Arrow.mk (C₁.dFrom i) ⟶ CategoryTheory.Arrow.mk (C₂.dFrom i)
--|   A morphism of chain complexes induces a morphism of arrows of the differentials out of each
--|   object.
-- total

--| def HomologicalComplex.Hom.sqTo.{v, u, u_1} {ι : Type u_1} {V : Type u}
--|    [CategoryTheory.Category.{v, u} V] [CategoryTheory.Limits.HasZeroMorphisms V]
--|    {c : ComplexShape ι} {C₁ C₂ : HomologicalComplex V c} (f : C₁.Hom C₂) (j : ι) :
--|    CategoryTheory.Arrow.mk (C₁.dTo j) ⟶ CategoryTheory.Arrow.mk (C₂.dTo j)
--|   A morphism of chain complexes induces a morphism of arrows of the differentials into each
--|   object.
-- total

--| def ChainComplex.of.d.{v, u, u_2} {V : Type u} [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] {α : Type u_2}
--|    [AddRightCancelSemigroup α] [One α] [DecidableEq α] (X : α → V)
--|    (d : (n : α) → X (n + 1) ⟶ X n) (i j : α) : X i ⟶ X j
--|   Auxiliary definition for differentials for `ChainComplex.of`.
-- `d j` on `i = j + 1` and `0` off the shape, as required of a complex.
-- total

--| abbrev ChainComplex.of.{v, u, u_2} {V : Type u} [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] {α : Type u_2}
--|    [AddRightCancelSemigroup α] [One α] [DecidableEq α] (X : α → V)
--|    (d : (n : α) → X (n + 1) ⟶ X n)
--|    (sq : ∀ (n : α), CategoryTheory.CategoryStruct.comp (d (n + 1)) (d n) = 0) :
--|    ChainComplex V α
--|   Construct an `α`-indexed chain complex from a dependently-typed differential.
-- total

--| abbrev ChainComplex.ofHom.{v, u, u_2} {V : Type u} [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] {α : Type u_2}
--|    [AddRightCancelSemigroup α] [One α] {X Y : ChainComplex V α}
--|    (f : (i : α) → X.X i ⟶ Y.X i)
--|    (comm :
--|      ∀ (i : α),
--|        CategoryTheory.CategoryStruct.comp (f (i + 1)) (Y.d (i + 1) i) =
--|          CategoryTheory.CategoryStruct.comp (X.d (i + 1) i) (f i)) :
--|    X ⟶ Y
--|   A constructor for chain maps between `α`-indexed chain complexes built using
--|   `ChainComplex.of`, from a dependently typed collection of morphisms.
-- total

--| def ChainComplex.mkAux.{v, u} {V : Type u} [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] (X₀ X₁ X₂ : V) (d₀ : X₁ ⟶ X₀)
--|    (d₁ : X₂ ⟶ X₁) (s : CategoryTheory.CategoryStruct.comp d₁ d₀ = 0)
--|    (succ :
--|      (S : CategoryTheory.ShortComplex V) →
--|        (X₃ : V) ×' (d₂ : X₃ ⟶ S.X₁) ×' CategoryTheory.CategoryStruct.comp d₂ S.f = 0) :
--|    ℕ → CategoryTheory.ShortComplex V
--|   Auxiliary definition for `mk`.
-- skip: auxiliary definition for `ChainComplex.mk`

--| def ChainComplex.mk.{v, u} {V : Type u} [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] (X₀ X₁ X₂ : V) (d₀ : X₁ ⟶ X₀)
--|    (d₁ : X₂ ⟶ X₁) (s : CategoryTheory.CategoryStruct.comp d₁ d₀ = 0)
--|    (succ :
--|      (S : CategoryTheory.ShortComplex V) →
--|        (X₃ : V) ×' (d₂ : X₃ ⟶ S.X₁) ×' CategoryTheory.CategoryStruct.comp d₂ S.f = 0) :
--|    ChainComplex V ℕ
--|   An inductive constructor for `ℕ`-indexed chain complexes.
--|
--|   You provide explicitly the first two differentials, then a function which takes two
--|   differentials and the fact they compose to zero, and returns the next object, its
--|   differential, and the fact it composes appropriately to zero.
--|
--|   See also `mk'`, which only sees the previous differential in the inductive step.
-- total

--| def ChainComplex.mkXIso.{v, u} {V : Type u} [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] (X₀ X₁ X₂ : V) (d₀ : X₁ ⟶ X₀)
--|    (d₁ : X₂ ⟶ X₁) (s : CategoryTheory.CategoryStruct.comp d₁ d₀ = 0)
--|    (succ :
--|      (S : CategoryTheory.ShortComplex V) →
--|        (X₃ : V) ×' (d₂ : X₃ ⟶ S.X₁) ×' CategoryTheory.CategoryStruct.comp d₂ S.f = 0)
--|    (n : ℕ) :
--|    (ChainComplex.mk X₀ X₁ X₂ d₀ d₁ s succ).X (n + 3) ≅
--|      (succ
--|          { X₁ := (ChainComplex.mk X₀ X₁ X₂ d₀ d₁ s succ).X (n + 2),
--|            X₂ := (ChainComplex.mk X₀ X₁ X₂ d₀ d₁ s succ).X (n + 1),
--|            X₃ := (ChainComplex.mk X₀ X₁ X₂ d₀ d₁ s succ).X n,
--|            f := (ChainComplex.mk X₀ X₁ X₂ d₀ d₁ s succ).d (n + 2) (n + 1),
--|            g := (ChainComplex.mk X₀ X₁ X₂ d₀ d₁ s succ).d (n + 1) n, zero := ⋯ }).fst
--|   The isomorphism from `(mk X₀ X₁ X₂ d₀ d₁ s succ).X (n + 3)` that is given by the inductive
--|   construction.
-- total

--| def ChainComplex.mk'.{v, u} {V : Type u} [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] (X₀ X₁ : V) (d : X₁ ⟶ X₀)
--|    (succ' :
--|      {X₀ X₁ : V} →
--|        (f : X₁ ⟶ X₀) →
--|          (X₂ : V) ×' (d : X₂ ⟶ X₁) ×' CategoryTheory.CategoryStruct.comp d f = 0) :
--|    ChainComplex V ℕ
--|   A simpler inductive constructor for `ℕ`-indexed chain complexes.
--|
--|   You provide explicitly the first differential, then a function which takes a differential, and
--|   returns the next object, its differential, and the fact it composes appropriately to zero.
-- total

--| def ChainComplex.mk'XIso.{v, u} {V : Type u} [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] (X₀ X₁ : V) (d₀ : X₁ ⟶ X₀)
--|    (succ' :
--|      {X₀ X₁ : V} →
--|        (f : X₁ ⟶ X₀) →
--|          (X₂ : V) ×' (d : X₂ ⟶ X₁) ×' CategoryTheory.CategoryStruct.comp d f = 0)
--|    (n : ℕ) :
--|    (ChainComplex.mk' X₀ X₁ d₀ fun {X₀ X₁} ↦ succ').X (n + 2) ≅
--|      (succ' ((ChainComplex.mk' X₀ X₁ d₀ fun {X₀ X₁} ↦ succ').d (n + 1) n)).fst
--|   The isomorphism from `(mk' X₀ X₁ d₀ succ').X (n + 2)` that is given by the inductive
--|   construction.
-- total

--| def ChainComplex.mkHomAux.{v, u} {V : Type u} [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] (P Q : ChainComplex V ℕ)
--|    (zero : P.X 0 ⟶ Q.X 0) (one : P.X 1 ⟶ Q.X 1)
--|    (one_zero_comm :
--|      CategoryTheory.CategoryStruct.comp one (Q.d 1 0) =
--|        CategoryTheory.CategoryStruct.comp (P.d 1 0) zero)
--|    (succ :
--|      (n : ℕ) →
--|        (p :
--|            (f : P.X n ⟶ Q.X n) ×'
--|              (f' : P.X (n + 1) ⟶ Q.X (n + 1)) ×'
--|                CategoryTheory.CategoryStruct.comp f' (Q.d (n + 1) n) =
--|                  CategoryTheory.CategoryStruct.comp (P.d (n + 1) n) f) →
--|          (f'' : P.X (n + 2) ⟶ Q.X (n + 2)) ×'
--|            CategoryTheory.CategoryStruct.comp f'' (Q.d (n + 2) (n + 1)) =
--|              CategoryTheory.CategoryStruct.comp (P.d (n + 2) (n + 1)) p.snd.fst)
--|    (n : ℕ) :
--|    (f : P.X n ⟶ Q.X n) ×'
--|      (f' : P.X (n + 1) ⟶ Q.X (n + 1)) ×'
--|        CategoryTheory.CategoryStruct.comp f' (Q.d (n + 1) n) =
--|          CategoryTheory.CategoryStruct.comp (P.d (n + 1) n) f
--|   An auxiliary construction for `mkHom`.
--|
--|   Here we build by induction a family of commutative squares, but don't require at the type
--|   level that these successive commutative squares actually agree. They do in fact agree, and we
--|   then capture that at the type level (i.e. by constructing a chain map) in `mkHom`.
-- skip: auxiliary definition for `ChainComplex.mkHom`

--| def ChainComplex.mkHom.{v, u} {V : Type u} [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] (P Q : ChainComplex V ℕ)
--|    (zero : P.X 0 ⟶ Q.X 0) (one : P.X 1 ⟶ Q.X 1)
--|    (one_zero_comm :
--|      CategoryTheory.CategoryStruct.comp one (Q.d 1 0) =
--|        CategoryTheory.CategoryStruct.comp (P.d 1 0) zero)
--|    (succ :
--|      (n : ℕ) →
--|        (p :
--|            (f : P.X n ⟶ Q.X n) ×'
--|              (f' : P.X (n + 1) ⟶ Q.X (n + 1)) ×'
--|                CategoryTheory.CategoryStruct.comp f' (Q.d (n + 1) n) =
--|                  CategoryTheory.CategoryStruct.comp (P.d (n + 1) n) f) →
--|          (f'' : P.X (n + 2) ⟶ Q.X (n + 2)) ×'
--|            CategoryTheory.CategoryStruct.comp f'' (Q.d (n + 2) (n + 1)) =
--|              CategoryTheory.CategoryStruct.comp (P.d (n + 2) (n + 1)) p.snd.fst) :
--|    P ⟶ Q
--|   A constructor for chain maps between `ℕ`-indexed chain complexes, working by induction on
--|   commutative squares.
--|
--|   You need to provide the components of the chain map in degrees 0 and 1, show that these form a
--|   commutative square, and then give a construction of each component, and the fact that it forms
--|   a commutative square with the previous component, using as an inductive hypothesis the data
--|   (and commutativity) of the previous two components.
-- total

--| def CochainComplex.of.d.{v, u, u_2} {V : Type u} [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] {α : Type u_2}
--|    [AddRightCancelSemigroup α] [One α] [DecidableEq α] (X : α → V)
--|    (d : (n : α) → X n ⟶ X (n + 1)) (i j : α) : X i ⟶ X j
--|   Auxiliary definition for differentials for `CochainComplex.of`.
-- `d i` on `i + 1 = j` and `0` off the shape, as required of a complex.
-- total

--| abbrev CochainComplex.of.{v, u, u_2} {V : Type u} [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] {α : Type u_2}
--|    [AddRightCancelSemigroup α] [One α] [DecidableEq α] (X : α → V)
--|    (d : (n : α) → X n ⟶ X (n + 1))
--|    (sq : ∀ (n : α), CategoryTheory.CategoryStruct.comp (d n) (d (n + 1)) = 0) :
--|    CochainComplex V α
--|   Construct an `α`-indexed cochain complex from a dependently-typed differential.
-- total

--| abbrev CochainComplex.ofHom.{v, u, u_2} {V : Type u} [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] {α : Type u_2}
--|    [AddRightCancelSemigroup α] [One α] {X Y : CochainComplex V α}
--|    (f : (i : α) → X.X i ⟶ Y.X i)
--|    (comm :
--|      ∀ (i : α),
--|        CategoryTheory.CategoryStruct.comp (f i) (Y.d i (i + 1)) =
--|          CategoryTheory.CategoryStruct.comp (X.d i (i + 1)) (f (i + 1))) :
--|    X ⟶ Y
--|   A constructor for chain maps between `α`-indexed cochain complexes built using
--|   `CochainComplex.of`, from a dependently typed collection of morphisms.
-- total

--| def CochainComplex.mkAux.{v, u} {V : Type u} [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] (X₀ X₁ X₂ : V) (d₀ : X₀ ⟶ X₁)
--|    (d₁ : X₁ ⟶ X₂) (s : CategoryTheory.CategoryStruct.comp d₀ d₁ = 0)
--|    (succ :
--|      (S : CategoryTheory.ShortComplex V) →
--|        (X₄ : V) ×' (d₂ : S.X₃ ⟶ X₄) ×' CategoryTheory.CategoryStruct.comp S.g d₂ = 0) :
--|    ℕ → CategoryTheory.ShortComplex V
--|   Auxiliary definition for `mk`.
-- skip: auxiliary definition for `CochainComplex.mk`

--| def CochainComplex.mk.{v, u} {V : Type u} [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] (X₀ X₁ X₂ : V) (d₀ : X₀ ⟶ X₁)
--|    (d₁ : X₁ ⟶ X₂) (s : CategoryTheory.CategoryStruct.comp d₀ d₁ = 0)
--|    (succ :
--|      (S : CategoryTheory.ShortComplex V) →
--|        (X₄ : V) ×' (d₂ : S.X₃ ⟶ X₄) ×' CategoryTheory.CategoryStruct.comp S.g d₂ = 0) :
--|    CochainComplex V ℕ
--|   An inductive constructor for `ℕ`-indexed cochain complexes.
--|
--|   You provide explicitly the first two differentials, then a function which takes two
--|   differentials and the fact they compose to zero, and returns the next object, its
--|   differential, and the fact it composes appropriately to zero.
--|
--|   See also `mk'`, which only sees the previous differential in the inductive step.
-- total

--| def CochainComplex.mk'.{v, u} {V : Type u} [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] (X₀ X₁ : V) (d : X₀ ⟶ X₁)
--|    (succ' :
--|      {X₀ X₁ : V} →
--|        (f : X₀ ⟶ X₁) →
--|          (X₂ : V) ×' (d : X₁ ⟶ X₂) ×' CategoryTheory.CategoryStruct.comp f d = 0) :
--|    CochainComplex V ℕ
--|   A simpler inductive constructor for `ℕ`-indexed cochain complexes.
--|
--|   You provide explicitly the first differential, then a function which takes a differential, and
--|   returns the next object, its differential, and the fact it composes appropriately to zero.
-- total

--| def CochainComplex.mkHomAux.{v, u} {V : Type u} [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] (P Q : CochainComplex V ℕ)
--|    (zero : P.X 0 ⟶ Q.X 0) (one : P.X 1 ⟶ Q.X 1)
--|    (one_zero_comm :
--|      CategoryTheory.CategoryStruct.comp zero (Q.d 0 1) =
--|        CategoryTheory.CategoryStruct.comp (P.d 0 1) one)
--|    (succ :
--|      (n : ℕ) →
--|        (p :
--|            (f : P.X n ⟶ Q.X n) ×'
--|              (f' : P.X (n + 1) ⟶ Q.X (n + 1)) ×'
--|                CategoryTheory.CategoryStruct.comp f (Q.d n (n + 1)) =
--|                  CategoryTheory.CategoryStruct.comp (P.d n (n + 1)) f') →
--|          (f'' : P.X (n + 2) ⟶ Q.X (n + 2)) ×'
--|            CategoryTheory.CategoryStruct.comp p.snd.fst (Q.d (n + 1) (n + 2)) =
--|              CategoryTheory.CategoryStruct.comp (P.d (n + 1) (n + 2)) f'')
--|    (n : ℕ) :
--|    (f : P.X n ⟶ Q.X n) ×'
--|      (f' : P.X (n + 1) ⟶ Q.X (n + 1)) ×'
--|        CategoryTheory.CategoryStruct.comp f (Q.d n (n + 1)) =
--|          CategoryTheory.CategoryStruct.comp (P.d n (n + 1)) f'
--|   An auxiliary construction for `mkHom`.
--|
--|   Here we build by induction a family of commutative squares, but don't require at the type
--|   level that these successive commutative squares actually agree. They do in fact agree, and we
--|   then capture that at the type level (i.e. by constructing a chain map) in `mkHom`.
-- skip: auxiliary definition for `CochainComplex.mkHom`

--| def CochainComplex.mkHom.{v, u} {V : Type u} [CategoryTheory.Category.{v, u} V]
--|    [CategoryTheory.Limits.HasZeroMorphisms V] (P Q : CochainComplex V ℕ)
--|    (zero : P.X 0 ⟶ Q.X 0) (one : P.X 1 ⟶ Q.X 1)
--|    (one_zero_comm :
--|      CategoryTheory.CategoryStruct.comp zero (Q.d 0 1) =
--|        CategoryTheory.CategoryStruct.comp (P.d 0 1) one)
--|    (succ :
--|      (n : ℕ) →
--|        (p :
--|            (f : P.X n ⟶ Q.X n) ×'
--|              (f' : P.X (n + 1) ⟶ Q.X (n + 1)) ×'
--|                CategoryTheory.CategoryStruct.comp f (Q.d n (n + 1)) =
--|                  CategoryTheory.CategoryStruct.comp (P.d n (n + 1)) f') →
--|          (f'' : P.X (n + 2) ⟶ Q.X (n + 2)) ×'
--|            CategoryTheory.CategoryStruct.comp p.snd.fst (Q.d (n + 1) (n + 2)) =
--|              CategoryTheory.CategoryStruct.comp (P.d (n + 1) (n + 2)) f'') :
--|    P ⟶ Q
--|   A constructor for chain maps between `ℕ`-indexed cochain complexes, working by induction on
--|   commutative squares.
--|
--|   You need to provide the components of the chain map in degrees 0 and 1, show that these form a
--|   commutative square, and then give a construction of each component, and the fact that it forms
--|   a commutative square with the previous component, using as an inductive hypothesis the data
--|   (and commutativity) of the previous two components.
-- total

/-! ## Tags of operations not declared in this module -/
