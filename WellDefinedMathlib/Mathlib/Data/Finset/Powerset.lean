module

public import Mathlib.Data.Finset.Powerset
import all Mathlib.Data.Finset.Powerset
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Lattice.Fold
public import WellDefinedMathlib.Mathlib.Data.Finset.Union
public import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Finset.Powerset`

Mirror of `Mathlib.Data.Finset.Powerset` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Finset.Powerset`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.powerset.{u_1} {α : Type u_1} (s : Finset α) : Finset (Finset α)
--|   When `s` is a finset, `s.powerset` is the finset of all subsets of `s` (seen as finsets).
-- total

--| def Finset.ssubsets.{u_1} {α : Type u_1} [DecidableEq α] (s : Finset α) :
--|    Finset (Finset α)
--|   For `s` a finset, `s.ssubsets` is the finset comprising strict subsets of `s`.
-- total

--| def Finset.decidableExistsOfDecidableSSubsets.{u_1} {α : Type u_1} [DecidableEq α]
--|    {s : Finset α} {p : (t : Finset α) → t ⊂ s → Prop}
--|    [(t : Finset α) → (h : t ⊂ s) → Decidable (p t h)] :
--|    Decidable (∃ t, ∃ (h : t ⊂ s), p t h)
--|   For predicate `p` decidable on ssubsets, it is decidable whether `p` holds for any ssubset.
-- total

--| def Finset.decidableForallOfDecidableSSubsets.{u_1} {α : Type u_1} [DecidableEq α]
--|    {s : Finset α} {p : (t : Finset α) → t ⊂ s → Prop}
--|    [(t : Finset α) → (h : t ⊂ s) → Decidable (p t h)] :
--|    Decidable (∀ (t : Finset α) (h : t ⊂ s), p t h)
--|   For predicate `p` decidable on ssubsets, it is decidable whether `p` holds for every ssubset.
-- total

--| def Finset.decidableExistsOfDecidableSSubsets'.{u_1} {α : Type u_1} [DecidableEq α]
--|    {s : Finset α} {p : Finset α → Prop}
--|    (hu : (t : Finset α) → t ⊂ s → Decidable (p t)) :
--|    Decidable (∃ t, ∃ (_ : t ⊂ s), p t)
--|   A version of `Finset.decidableExistsOfDecidableSSubsets` with a non-dependent `p`. Typeclass
--|   inference cannot find `hu` here, so this is not an instance.
-- total

--| def Finset.decidableForallOfDecidableSSubsets'.{u_1} {α : Type u_1} [DecidableEq α]
--|    {s : Finset α} {p : Finset α → Prop}
--|    (hu : (t : Finset α) → t ⊂ s → Decidable (p t)) : Decidable (∀ t ⊂ s, p t)
--|   A version of `Finset.decidableForallOfDecidableSSubsets` with a non-dependent `p`. Typeclass
--|   inference cannot find `hu` here, so this is not an instance.
-- total

--| def Finset.powersetCard.{u_1} {α : Type u_1} (n : ℕ) (s : Finset α) : Finset (Finset α)
--|   Given an integer `n` and a finset `s`, then `powersetCard n s` is the finset of subsets of `s`
--|   of cardinality `n`.
-- total

/-! ## Tags of operations not declared in this module -/
