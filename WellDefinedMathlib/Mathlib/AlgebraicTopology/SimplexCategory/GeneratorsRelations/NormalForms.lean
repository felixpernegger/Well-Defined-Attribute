module

public import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms
import all Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.CategoryTheory.ConcreteCategory.Forget
public import WellDefinedMathlib.Mathlib.CategoryTheory.Limits.Shapes.Products
public import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
public import WellDefinedMathlib.Mathlib.Data.Finset.Prod
public import WellDefinedMathlib.Mathlib.Data.Finset.Sort
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.PNat.Notation
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms`

Mirror of `Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimplexCategoryGenRel.IsAdmissible.getElemAsFin {m : ℕ} {L : List ℕ}
--|    (hl : SimplexCategoryGenRel.IsAdmissible m L) (k : ℕ) (hK : k < L.length) :
--|    Fin (m + k + 1)
--|   An element of an `m`-admissible list, as an element of the appropriate `Fin`
-- total

--| def SimplexCategoryGenRel.IsAdmissible.head {m a : ℕ} {L : List ℕ}
--|    (hl : SimplexCategoryGenRel.IsAdmissible m (a :: L)) : Fin (m + 1)
--|   The head of an `m`-admissible list.
-- total

--| def SimplexCategoryGenRel.simplicialInsert (a : ℕ) : List ℕ → List ℕ
--|   The construction `simplicialInsert` describes inserting an element in a list of integer and
--|   moving it to its "right place" according to the simplicial relations. Somewhat miraculously,
--|   the algorithm is the same for the first or the fifth simplicial relations, making it "valid"
--|   when we treat the list as a normal form for a morphism satisfying `P_δ`, or for a morphism
--|   satisfying `P_σ`!
--|
--|   This is similar in nature to `List.orderedInsert`, but note that we increment one of the
--|   element every time we perform an exchange, making it a different construction.
-- total

--| def SimplexCategoryGenRel.standardσ (L : List ℕ) {m₁ m₂ : ℕ} (h : m₂ + L.length = m₁) :
--|    SimplexCategoryGenRel.mk m₁ ⟶ SimplexCategoryGenRel.mk m₂
--|   Given a sequence `L = [ i 0, ..., i b ]`, `standardσ m L` i is the morphism `σ (i b) ≫ … ≫ σ
--|   (i 0)`. The construction is provided for any list of natural numbers, but it is intended to
--|   behave well only when the list is admissible.
-- Questionable: the docstring says it is "intended to behave well only when
-- the list is admissible". Out-of-range entries wrap around (`Fin.ofNat`); unsorted in-range lists
-- still give an honest composite.
declare_well_defined (L : List ℕ) {m₁ m₂ : ℕ} (h : m₂ + L.length = m₁) :
    SimplexCategoryGenRel.standardσ L h if SimplexCategoryGenRel.IsAdmissible m₂ L by
  · subst h
    cases h_wd with
    | singleton ha => omega
    | cons_cons _ _ ha => omega

--| def SimplexCategoryGenRel.simplicialEvalσ (L : List ℕ) : ℕ → ℕ
--|   `simplicialEvalσ` is a lift to ℕ of `(toSimplexCategory.map (standardσ m L _ _)).toOrderHom`.
--|   Rather than defining it as such, we define it inductively for less painful inductive
--|   reasoning, (see `simplicialEvalσ_of_isAdmissible`). It is expected to produce the correct
--|   result only if `L` is admissible, and values for non-admissible lists should be considered
--|   junk values. Similarly, values for out-of-bounds inputs are junk values.
-- Questionable: "admissible" and "out of bounds" refer to an `m` that is not an argument, so it is
-- quantified here (cf. `simplicialEvalσ_of_isAdmissible`: `IsAdmissible m L`, `j < m + L.length +
-- 1`).
-- Admissibility is monotone in `m`, so this amounts to `L` being strictly increasing.
declare_well_defined (L : List ℕ) (j : ℕ) : SimplexCategoryGenRel.simplicialEvalσ L j if
    ∃ m, SimplexCategoryGenRel.IsAdmissible m L ∧ j ≤ m + L.length

/-! ## Tags of operations not declared in this module -/
