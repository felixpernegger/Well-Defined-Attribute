module

public import Mathlib.ModelTheory.Basic
import all Mathlib.ModelTheory.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
public import WellDefinedMathlib.Mathlib.Data.Finset.Union
public import WellDefinedMathlib.Mathlib.Data.Fintype.Card
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Defs

/-!
# Well-definedness tags for `Mathlib.ModelTheory.Basic`

Mirror of `Mathlib.ModelTheory.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.ModelTheory.Basic`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev FirstOrder.Language.IsRelational.{u, v} (L : FirstOrder.Language) : Prop
--|   A language is relational when it has no function symbols.
-- total

--| abbrev FirstOrder.Language.IsAlgebraic.{u, v} (L : FirstOrder.Language) : Prop
--|   A language is algebraic when it has no relation symbols.
-- total

--| def FirstOrder.Language.empty : FirstOrder.Language
--|   The empty language has no symbols.
-- total

--| def FirstOrder.Language.sum.{u, v, u', v'} (L : FirstOrder.Language)
--|    (L' : FirstOrder.Language) : FirstOrder.Language
--|   The sum of two languages consists of the disjoint union of their symbols.
-- total

--| abbrev FirstOrder.Language.Constants.{u, v} (L : FirstOrder.Language) : Type u
--|   The type of constants in a given language.
-- total

--| abbrev FirstOrder.Language.Symbols.{u, v} (L : FirstOrder.Language) : Type (max u v)
--|   The type of symbols in a given language.
-- total

--| def FirstOrder.Language.card.{u, v} (L : FirstOrder.Language) : Cardinal.{max u v}
--|   The cardinality of a language is the cardinality of its type of symbols.
-- The cardinal of the type of symbols.
-- total

--| def FirstOrder.Language.Inhabited.trivialStructure.{u, v, u_1} (L : FirstOrder.Language)
--|    {α : Type u_1} [Inhabited α] : L.Structure α
--|   Used for defining `FirstOrder.Language.Theory.ModelType.instInhabited`.
-- total

--| def FirstOrder.Language.constantMap.{u, v, w} {L : FirstOrder.Language} {M : Type w}
--|    [L.Structure M] (c : L.Constants) : M
--|   Interpretation of a constant symbol
-- total

--| instance FirstOrder.Language.instCoeTCConstants.{u, v, w} {L : FirstOrder.Language}
--|    {M : Type w} [L.Structure M] : CoeTC L.Constants M

--| instance FirstOrder.Language.Hom.instFunLike.{u, v, w, w'} {L : FirstOrder.Language}
--|    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] : FunLike (L.Hom M N) M N

--| def FirstOrder.Language.Hom.id.{u, v, w} (L : FirstOrder.Language) (M : Type w)
--|    [L.Structure M] : L.Hom M M
--|   The identity map from a structure to itself.
-- total

--| def FirstOrder.Language.Hom.comp.{u, v, w, w', u_1} {L : FirstOrder.Language} {M : Type w}
--|    {N : Type w'} [L.Structure M] [L.Structure N] {P : Type u_1} [L.Structure P]
--|    (hnp : L.Hom N P) (hmn : L.Hom M N) : L.Hom M P
--|   Composition of first-order homomorphisms.
-- total

--| def FirstOrder.Language.HomClass.toHom.{u, v, u_3, u_4, u_5} {L : FirstOrder.Language}
--|    {F : Type u_3} {M : Type u_4} {N : Type u_5} [L.Structure M] [L.Structure N]
--|    [FunLike F M N] [L.HomClass F M N] : F → L.Hom M N
--|   Any element of a `HomClass` can be realized as a first order homomorphism.
-- total

--| instance FirstOrder.Language.Embedding.funLike.{u, v, w, w'} {L : FirstOrder.Language}
--|    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
--|    FunLike (L.Embedding M N) M N

--| def FirstOrder.Language.Embedding.toHom.{u, v, w, w'} {L : FirstOrder.Language}
--|    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
--|    L.Embedding M N → L.Hom M N
--|   A first-order embedding is also a first-order homomorphism.
-- total

--| def FirstOrder.Language.Embedding.ofInjective.{u, v, w, w'} {L : FirstOrder.Language}
--|    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [L.IsAlgebraic]
--|    {f : L.Hom M N} (hf : Function.Injective ⇑f) : L.Embedding M N
--|   In an algebraic language, any injective homomorphism is an embedding.
-- total

--| def FirstOrder.Language.Embedding.refl.{u, v, w} (L : FirstOrder.Language) (M : Type w)
--|    [L.Structure M] : L.Embedding M M
--|   The identity embedding from a structure to itself.
-- total

--| def FirstOrder.Language.Embedding.comp.{u, v, w, w', u_1} {L : FirstOrder.Language}
--|    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {P : Type u_1}
--|    [L.Structure P] (hnp : L.Embedding N P) (hmn : L.Embedding M N) : L.Embedding M P
--|   Composition of first-order embeddings.
-- total

--| def FirstOrder.Language.StrongHomClass.toEmbedding.{u, v, u_3, u_4, u_5}
--|    {L : FirstOrder.Language} {F : Type u_3} {M : Type u_4} {N : Type u_5}
--|    [L.Structure M] [L.Structure N] [FunLike F M N] [EmbeddingLike F M N]
--|    [L.StrongHomClass F M N] : F → L.Embedding M N
--|   Any element of an injective `StrongHomClass` can be realized as a first order embedding.
-- total

--| instance FirstOrder.Language.Equiv.instEquivLike.{u, v, w, w'} {L : FirstOrder.Language}
--|    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
--|    EquivLike (L.Equiv M N) M N

--| def FirstOrder.Language.Equiv.symm.{u, v, w, w'} {L : FirstOrder.Language} {M : Type w}
--|    {N : Type w'} [L.Structure M] [L.Structure N] (f : L.Equiv M N) : L.Equiv N M
--|   The inverse of a first-order equivalence is a first-order equivalence.
-- total

--| def FirstOrder.Language.Equiv.toEmbedding.{u, v, w, w'} {L : FirstOrder.Language}
--|    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
--|    L.Equiv M N → L.Embedding M N
--|   A first-order equivalence is also a first-order embedding.
-- total

--| def FirstOrder.Language.Equiv.toHom.{u, v, w, w'} {L : FirstOrder.Language} {M : Type w}
--|    {N : Type w'} [L.Structure M] [L.Structure N] : L.Equiv M N → L.Hom M N
--|   A first-order equivalence is also a first-order homomorphism.
-- total

--| def FirstOrder.Language.Equiv.refl.{u, v, w} (L : FirstOrder.Language) (M : Type w)
--|    [L.Structure M] : L.Equiv M M
--|   The identity equivalence from a structure to itself.
-- total

--| def FirstOrder.Language.Equiv.comp.{u, v, w, w', u_1} {L : FirstOrder.Language}
--|    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {P : Type u_1}
--|    [L.Structure P] (hnp : L.Equiv N P) (hmn : L.Equiv M N) : L.Equiv M P
--|   Composition of first-order equivalences.
-- total

--| def FirstOrder.Language.StrongHomClass.toEquiv.{u, v, u_3, u_4, u_5}
--|    {L : FirstOrder.Language} {F : Type u_3} {M : Type u_4} {N : Type u_5}
--|    [L.Structure M] [L.Structure N] [EquivLike F M N] [L.StrongHomClass F M N] :
--|    F → L.Equiv M N
--|   Any element of a bijective `StrongHomClass` can be realized as a first order isomorphism.
-- total

--| instance FirstOrder.Language.sumStructure.{u_3, u_4, u_5, u_6, u_7} (L₁ : FirstOrder.Language)
--|    (L₂ : FirstOrder.Language) (S : Type u_3) [L₁.Structure S] [L₂.Structure S] :
--|    (L₁.sum L₂).Structure S

--| def FirstOrder.Language.emptyStructure.{w} {M : Type w} :
--|    FirstOrder.Language.empty.Structure M
--|   Any type can be made uniquely into a structure over the empty language.
-- total

--| instance FirstOrder.Language.instUniqueStructureEmpty.{w} {M : Type w} :
--|    Unique (FirstOrder.Language.empty.Structure M)

--| def Function.emptyHom.{w, w'} {M : Type w} {N : Type w'}
--|    [FirstOrder.Language.empty.Structure M] [FirstOrder.Language.empty.Structure N]
--|    (f : M → N) : FirstOrder.Language.empty.Hom M N
--|   Makes a `Language.empty.Hom` out of any function. This is only needed because there is no
--|   instance of `FunLike (M → N) M N`, and thus no instance of `Language.empty.HomClass M N`.
-- total

--| def Equiv.inducedStructure.{u_1, u_2, u_3, u_4} {L : FirstOrder.Language} {M : Type u_1}
--|    {N : Type u_2} [L.Structure M] (e : M ≃ N) : L.Structure N
--|   A structure induced by a bijection.
-- total

--| def Equiv.inducedStructureEquiv.{u_1, u_2, u_3, u_4} {L : FirstOrder.Language}
--|    {M : Type u_1} {N : Type u_2} [L.Structure M] (e : M ≃ N) : L.Equiv M N
--|   A bijection as a first-order isomorphism with the induced structure on the codomain.
-- total

/-! ## Tags of operations not declared in this module -/
