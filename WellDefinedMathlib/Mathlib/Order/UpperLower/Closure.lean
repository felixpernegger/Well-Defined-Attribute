module

public import Mathlib.Order.UpperLower.Closure
import all Mathlib.Order.UpperLower.Closure
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Logic.Embedding.Basic
public import WellDefinedMathlib.Mathlib.Order.SetNotation
public import WellDefinedMathlib.Mathlib.Order.SymmDiff
public import WellDefinedMathlib.Mathlib.Order.TypeTags

/-!
# Well-definedness tags for `Mathlib.Order.UpperLower.Closure`

Mirror of `Mathlib.Order.UpperLower.Closure` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Order.UpperLower.Closure`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def upperClosure.{u_1} {α : Type u_1} [Preorder α] (s : Set α) : UpperSet α
--|   The greatest upper set containing a given set.
-- total

--| def lowerClosure.{u_1} {α : Type u_1} [Preorder α] (s : Set α) : LowerSet α
--|   The least lower set containing a given set.
-- total

--| def giUpperClosureCoe.{u_1} {α : Type u_1} [Preorder α] :
--|    GaloisInsertion (⇑OrderDual.toDual ∘ upperClosure) (SetLike.coe ∘ ⇑OrderDual.ofDual)
--|   `upperClosure` forms a reversed Galois insertion with the coercion from upper sets to sets.
-- total

--| def giLowerClosureCoe.{u_1} {α : Type u_1} [Preorder α] :
--|    GaloisInsertion lowerClosure SetLike.coe
--|   `lowerClosure` forms a Galois insertion with the coercion from lower sets to sets.
-- total

--| def UpperSet.sdiff.{u_1} {α : Type u_1} [Preorder α] (s : UpperSet α) (t : Set α) :
--|    UpperSet α
--|   The biggest upper subset of an upper set `s` disjoint from a set `t`.
-- total

--| def LowerSet.sdiff.{u_1} {α : Type u_1} [Preorder α] (s : LowerSet α) (t : Set α) :
--|    LowerSet α
--|   The biggest lower subset of a lower set `s` disjoint from a set `t`.
-- total

--| def UpperSet.erase.{u_1} {α : Type u_1} [Preorder α] (s : UpperSet α) (a : α) : UpperSet α
--|   The biggest upper subset of an upper set `s` not containing an element `a`.
-- total

--| def LowerSet.erase.{u_1} {α : Type u_1} [Preorder α] (s : LowerSet α) (a : α) : LowerSet α
--|   The biggest lower subset of a lower set `s` not containing an element `a`.
-- total

/-! ## Tags of operations not declared in this module -/
