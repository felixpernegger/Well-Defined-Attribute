module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import all Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Eval.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Span

/-!
# Well-definedness tags for `Mathlib.FieldTheory.IntermediateField.Adjoin.Defs`

Mirror of `Mathlib.FieldTheory.IntermediateField.Adjoin.Defs` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.FieldTheory.IntermediateField.Adjoin.Defs`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def IntermediateField.adjoin.{u_1, u_2} (F : Type u_1) [Field F] {E : Type u_2} [Field E]
--|    [Algebra F E] (S : Set E) : IntermediateField F E
--|   `adjoin F S` extends a field `F` by adjoining a set `S ⊆ E`.
-- total

--| def IntermediateField.gi.{u_1, u_2} {F : Type u_1} [Field F] {E : Type u_2} [Field E]
--|    [Algebra F E] : GaloisInsertion (IntermediateField.adjoin F) fun x ↦ ↑x
--|   Galois insertion between `adjoin` and `coe`.
-- total

--| instance IntermediateField.instCompleteLattice.{u_1, u_2} {F : Type u_1} [Field F]
--|    {E : Type u_2} [Field E] [Algebra F E] : CompleteLattice (IntermediateField F E)

--| instance IntermediateField.instAlgebraSubtypeMemMin.{u_1, u_2} {F : Type u_1} [Field F]
--|    {E : Type u_2} [Field E] [Algebra F E] (K₁ K₂ : IntermediateField F E) :
--|    Algebra ↥(K₁ ⊓ K₂) ↥K₁

--| instance IntermediateField.instAlgebraSubtypeMemMin_1.{u_1, u_2} {F : Type u_1} [Field F]
--|    {E : Type u_2} [Field E] [Algebra F E] (K₁ K₂ : IntermediateField F E) :
--|    Algebra ↥(K₁ ⊓ K₂) ↥K₂

--| instance IntermediateField.instUnique.{u_1} {F : Type u_1} [Field F] :
--|    Unique (IntermediateField F F)

--| def IntermediateField.botEquiv.{u_1, u_2} (F : Type u_1) [Field F] (E : Type u_2)
--|    [Field E] [Algebra F E] : ↥⊥ ≃ₐ[F] F
--|   The bottom `IntermediateField` is isomorphic to the field.
-- total

--| instance IntermediateField.algebraOverBot.{u_1, u_2} {F : Type u_1} [Field F] {E : Type u_2}
--|    [Field E] [Algebra F E] : Algebra (↥⊥) F

--| def IntermediateField.topEquiv.{u_1, u_2} {F : Type u_1} [Field F] {E : Type u_2}
--|    [Field E] [Algebra F E] : ↥⊤ ≃ₐ[F] E
--|   The top `IntermediateField` is isomorphic to the field.
--|
--|   This is the intermediate field version of `Subalgebra.topEquiv`.
-- total

--| instance IntermediateField.adjoin.fieldCoe.{u_1, u_2} (F : Type u_1) [Field F] {E : Type u_2}
--|    [Field E] [Algebra F E] (S : Set E) : CoeTC F ↥(IntermediateField.adjoin F S)

--| instance IntermediateField.adjoin.setCoe.{u_1, u_2} (F : Type u_1) [Field F] {E : Type u_2}
--|    [Field E] [Algebra F E] (S : Set E) : CoeTC ↑S ↥(IntermediateField.adjoin F S)

--| def IntermediateField.AdjoinSimple.gen.{u_1, u_2} (F : Type u_1) [Field F] {E : Type u_2}
--|    [Field E] [Algebra F E] (α : E) : ↥F⟮α⟯
--|   generator of `F⟮α⟯`
-- total

--| def IntermediateField.RingHom.adjoinAlgebraMap.{u_3, u_4, u_5} {A : Type u_3}
--|    {B : Type u_4} {C : Type u_5} [Field A] [Field B] [Field C] [Algebra A B]
--|    [Algebra B C] [Algebra A C] [IsScalarTower A B C] (b : B) :
--|    ↥A⟮b⟯ →+* ↥A⟮(algebraMap B C) b⟯
--|   Ring homomorphism between `A⟮b⟯` and `A⟮↑b⟯`.
-- total

--| instance IntermediateField.instAlgebraSubtypeMemAdjoinSingletonSetCoeRingHomAlgebraMap.{u_3,
--|      u_4, u_5}
--|    {A : Type u_3} {B : Type u_4} {C : Type u_5} [Field A] [Field B] [Field C]
--|    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] (b : B) :
--|    Algebra ↥A⟮b⟯ ↥A⟮(algebraMap B C) b⟯

--| def IntermediateField.FG.{u_1, u_2} {F : Type u_1} [Field F] {E : Type u_2} [Field E]
--|    [Algebra F E] (S : IntermediateField F E) : Prop
--|   An intermediate field `S` is finitely generated if there exists `t : Finset E` such that
--|   `IntermediateField.adjoin F t = S`.
--|
--|   We use the class `Algebra.EssFiniteType F E` instead of `(⊤ : IntermediateField F E).FG` to
--|   say that `E` is finitely generated as an `F` extension. See `IntermediateField.fg_top_iff`.
-- total

/-! ## Tags of operations not declared in this module -/
