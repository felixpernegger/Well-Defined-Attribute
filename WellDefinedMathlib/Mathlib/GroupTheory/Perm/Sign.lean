module

public import Mathlib.GroupTheory.Perm.Sign
import all Mathlib.GroupTheory.Perm.Sign
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.Lattice
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.Data.Finset.Sort
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.PNat.Notation
public import WellDefinedMathlib.Mathlib.GroupTheory.Perm.Support

/-!
# Well-definedness tags for `Mathlib.GroupTheory.Perm.Sign`

Mirror of `Mathlib.GroupTheory.Perm.Sign` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.GroupTheory.Perm.Sign`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Equiv.Perm.modSwap.{u} {α : Type u} [DecidableEq α] (i j : α) : Setoid (Equiv.Perm α)
--|   `modSwap i j` contains permutations up to swapping `i` and `j`.
--|
--|   We use this to partition permutations in `Matrix.det_zero_of_row_eq`, such that each partition
--|   sums up to `0`.
-- total

--| def Equiv.Perm.swapFactorsAux.{u} {α : Type u} [DecidableEq α] (l : List α)
--|    (f : Equiv.Perm α) :
--|    (∀ {x : α}, f x ≠ x → x ∈ l) → { l // l.prod = f ∧ ∀ g ∈ l, g.IsSwap }
--|   Given a list `l : List α` and a permutation `f : Perm α` such that the nonfixed points of `f`
--|   are in `l`, recursively factors `f` as a product of transpositions.
-- skip: implementation detail of `Equiv.Perm.swapFactors`

--| def Equiv.Perm.swapFactors.{u} {α : Type u} [DecidableEq α] [Fintype α] [LinearOrder α]
--|    (f : Equiv.Perm α) : { l // l.prod = f ∧ ∀ g ∈ l, g.IsSwap }
--|   `swapFactors` represents a permutation as a product of a list of transpositions. The
--|   representation is nonunique and depends on the linear order structure. For types without
--|   linear order `truncSwapFactors` can be used.
-- total

--| def Equiv.Perm.truncSwapFactors.{u} {α : Type u} [DecidableEq α] [Fintype α]
--|    (f : Equiv.Perm α) : Trunc { l // l.prod = f ∧ ∀ g ∈ l, g.IsSwap }
--|   This computably represents the fact that any permutation can be represented as the product of
--|   a list of transpositions.
-- total

--| def Equiv.Perm.finPairsLT (n : ℕ) : Finset ((_ : Fin n) × Fin n)
--|   set of all pairs (⟨a, b⟩ : Σ a : fin n, fin n) such that b < a
-- total

--| def Equiv.Perm.signAux {n : ℕ} (a : Equiv.Perm (Fin n)) : ℤˣ
--|   `signAux σ` is the sign of a permutation on `Fin n`, defined as the parity of the number of
--|   pairs `(x₁, x₂)` such that `x₂ < x₁` but `σ x₁ ≤ σ x₂`
-- skip: implementation detail of `Equiv.Perm.sign`

--| def Equiv.Perm.signBijAux {n : ℕ} (f : Equiv.Perm (Fin n)) (a : (_ : Fin n) × Fin n) :
--|    (_ : Fin n) × Fin n
--|   `signBijAux f ⟨a, b⟩` returns the pair consisting of `f a` and `f b` in decreasing order.
-- skip: implementation detail of `Equiv.Perm.signAux`

--| def Equiv.Perm.signAux2.{u} {α : Type u} [DecidableEq α] : List α → Equiv.Perm α → ℤˣ
--|   When the list `l : List α` contains all nonfixed points of the permutation `f : Perm α`,
--|   `signAux2 l f` recursively calculates the sign of `f`.
-- skip: implementation detail of `Equiv.Perm.sign`

--| def Equiv.Perm.signAux3.{u} {α : Type u} [DecidableEq α] [Finite α] (f : Equiv.Perm α)
--|    {s : Multiset α} : (∀ (x : α), x ∈ s) → ℤˣ
--|   When the multiset `s : Multiset α` contains all nonfixed points of the permutation `f : Perm
--|   α`, `signAux2 f _` recursively calculates the sign of `f`.
-- skip: implementation detail of `Equiv.Perm.sign`

--| def Equiv.Perm.sign.{u} {α : Type u} [DecidableEq α] [Fintype α] : Equiv.Perm α →* ℤˣ
--|   `SignType.sign` of a permutation returns the signature or parity of a permutation, `1` for
--|   even permutations, `-1` for odd permutations. It is the unique surjective group homomorphism
--|   from `Perm α` to the group with two elements.
-- total

--| def Equiv.Perm.ofSign.{u} {α : Type u} [DecidableEq α] [Fintype α] (s : ℤˣ) :
--|    Finset (Equiv.Perm α)
--|   Permutations of a given sign.
-- total

/-! ## Tags of operations not declared in this module -/
