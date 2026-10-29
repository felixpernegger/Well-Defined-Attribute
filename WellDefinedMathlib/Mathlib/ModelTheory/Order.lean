module

public import Mathlib.ModelTheory.Order
import all Mathlib.ModelTheory.Order
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Order.Round
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Data.Finset.Sort
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic
public import WellDefinedMathlib.Mathlib.ModelTheory.Basic
public import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.ModelTheory.Order`

Mirror of `Mathlib.ModelTheory.Order` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.ModelTheory.Order`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def FirstOrder.Language.instDecidableEqOrderRel.decEq {a✝ : ℕ}
--|    (x✝ x✝¹ : FirstOrder.Language.orderRel a✝) : Decidable (x✝ = x✝¹)
-- total

--| def FirstOrder.Language.order : FirstOrder.Language
--|   The relational language consisting of a single relation representing `≤`.
-- total

--| instance FirstOrder.Language.order.instUniqueSigmaNatRelations :
--|    Unique ((n : ℕ) × FirstOrder.Language.order.Relations n)

--| instance FirstOrder.Language.order.instUniqueSymbols : Unique FirstOrder.Language.order.Symbols

--| instance FirstOrder.Language.instIsOrderedOrder : FirstOrder.Language.order.IsOrdered

--| def FirstOrder.Language.Term.le.{u, v, w} {L : FirstOrder.Language} {α : Type w} {n : ℕ}
--|    [L.IsOrdered] (t₁ t₂ : L.Term (α ⊕ Fin n)) : L.BoundedFormula α n
--|   Joins two terms `t₁, t₂` in a formula representing `t₁ ≤ t₂`.
-- total

--| def FirstOrder.Language.Term.lt.{u, v, w} {L : FirstOrder.Language} {α : Type w} {n : ℕ}
--|    [L.IsOrdered] (t₁ t₂ : L.Term (α ⊕ Fin n)) : L.BoundedFormula α n
--|   Joins two terms `t₁, t₂` in a formula representing `t₁ < t₂`.
-- total

--| def FirstOrder.Language.orderLHom.{u, v} (L : FirstOrder.Language) [L.IsOrdered] :
--|    FirstOrder.Language.order →ᴸ L
--|   The language homomorphism sending the unique symbol `≤` of `Language.order` to `≤` in an
--|   ordered language.
-- total

--| def FirstOrder.Language.preorderTheory.{u, v} (L : FirstOrder.Language) [L.IsOrdered] :
--|    L.Theory
--|   The theory of preorders.
-- total

--| def FirstOrder.Language.partialOrderTheory.{u, v} (L : FirstOrder.Language)
--|    [L.IsOrdered] : L.Theory
--|   The theory of partial orders.
-- total

--| def FirstOrder.Language.linearOrderTheory.{u, v} (L : FirstOrder.Language) [L.IsOrdered] :
--|    L.Theory
--|   The theory of linear orders.
-- total

--| def FirstOrder.Language.noTopOrderSentence.{u, v} (L : FirstOrder.Language)
--|    [L.IsOrdered] : L.Sentence
--|   A sentence indicating that an order has no top element: $\forall x, \exists y, \neg y \le x$.
-- total

--| def FirstOrder.Language.noBotOrderSentence.{u, v} (L : FirstOrder.Language)
--|    [L.IsOrdered] : L.Sentence
--|   A sentence indicating that an order has no bottom element: $\forall x, \exists y, \neg x \le
--|   y$.
-- total

--| def FirstOrder.Language.denselyOrderedSentence.{u, v} (L : FirstOrder.Language)
--|    [L.IsOrdered] : L.Sentence
--|   A sentence indicating that an order is dense: $\forall x, \forall y, x < y \to \exists z, x <
--|   z \wedge z < y$.
-- total

--| def FirstOrder.Language.dlo.{u, v} (L : FirstOrder.Language) [L.IsOrdered] : L.Theory
--|   The theory of dense linear orders without endpoints.
-- total

--| instance FirstOrder.Language.sum.instIsOrdered.{u, v} {L : FirstOrder.Language} :
--|    (L.sum FirstOrder.Language.order).IsOrdered

--| def FirstOrder.Language.orderStructure.{w'} (M : Type w') [LE M] :
--|    FirstOrder.Language.order.Structure M
--|   Any linearly-ordered type is naturally a structure in the language `Language.order`. This is
--|   not an instance, because sometimes the `Language.order.Structure` is defined first.
-- total

--| def FirstOrder.Language.leOfStructure.{u, v, w'} (L : FirstOrder.Language) (M : Type w')
--|    [L.IsOrdered] [L.Structure M] : LE M
--|   Any structure in an ordered language can be ordered correspondingly.
-- total

--| def FirstOrder.Language.decidableLEOfStructure.{u, v, w'} (L : FirstOrder.Language)
--|    (M : Type w') [L.IsOrdered] [L.Structure M]
--|    [h :
--|      DecidableRel fun a b ↦
--|        FirstOrder.Language.Structure.RelMap FirstOrder.Language.leSymb ![a, b]] :
--|    DecidableLE M
--|   The order structure on an ordered language is decidable.
-- total

--| def FirstOrder.Language.preorderOfModels.{u, v, w'} (L : FirstOrder.Language)
--|    (M : Type w') [L.IsOrdered] [L.Structure M] [h : M ⊨ L.preorderTheory] : Preorder M
--|   Any model of a theory of preorders is a preorder.
-- total

--| def FirstOrder.Language.partialOrderOfModels.{u, v, w'} (L : FirstOrder.Language)
--|    (M : Type w') [L.IsOrdered] [L.Structure M] [h : M ⊨ L.partialOrderTheory] :
--|    PartialOrder M
--|   Any model of a theory of partial orders is a partial order.
-- total

--| def FirstOrder.Language.linearOrderOfModels.{u, v, w'} (L : FirstOrder.Language)
--|    (M : Type w') [L.IsOrdered] [L.Structure M] [h : M ⊨ L.linearOrderTheory]
--|    [DecidableRel fun a b ↦
--|        FirstOrder.Language.Structure.RelMap FirstOrder.Language.leSymb ![a, b]] :
--|    LinearOrder M
--|   Any model of a theory of linear orders is a linear order.
-- total

/-! ## Tags of operations not declared in this module -/
