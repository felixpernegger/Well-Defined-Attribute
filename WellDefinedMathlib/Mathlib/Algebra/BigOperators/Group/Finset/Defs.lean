module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Group.Prod
public import WellDefinedMathlib.Mathlib.Data.Fintype.Sets

/-!
# Well-definedness tags for `Mathlib.Algebra.BigOperators.Group.Finset.Defs`

Mirror of `Mathlib.Algebra.BigOperators.Group.Finset.Defs` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Algebra.BigOperators.Group.Finset.Defs`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.prod.{u_1, u_3} {ι : Type u_1} {M : Type u_3} [CommMonoid M] (s : Finset ι)
--|    (f : ι → M) : M
--|   `∏ x ∈ s, f x` is the product of `f x` as `x` ranges over the elements of the finite set `s`.
--|
--|   When the index type is a `Fintype`, the notation `∏ x, f x`, is a shorthand for `∏ x ∈
--|   Finset.univ, f x`.
-- trusted: delegation, the body needs `DefinedAt (f x)` for all `x`, the tag gives it for `x ∈ s`
declare_well_defined trusted {ι M : Type*} [CommMonoid M] (s : Finset ι) (f : ι → M) :
  Finset.prod s f if ∀ x ∈ s, DefinedAt (f x)

--| def Finset.sum.{u_1, u_3} {ι : Type u_1} {M : Type u_3} [AddCommMonoid M] (s : Finset ι)
--|    (f : ι → M) : M
--|   `∑ x ∈ s, f x` is the sum of `f x` as `x` ranges over the elements of the finite set `s`.
--|
--|   When the index type is a `Fintype`, the notation `∑ x, f x`, is a shorthand for `∑ x ∈
--|   Finset.univ, f x`.
-- Big operators only evaluate the function on the elements of the finset.
-- trusted: delegation, the body needs `DefinedAt (f x)` for all `x`, the tag gives it for `x ∈ s`
declare_well_defined trusted {ι M : Type*} [AddCommMonoid M] (s : Finset ι) (f : ι → M) :
  Finset.sum s f if ∀ x ∈ s, DefinedAt (f x)

--| def LibraryNote.operator_precedence_of_big_operators : Batteries.Util.LibraryNote
--|   There is no established mathematical convention for the operator precedence of big operators
--|   like `∏` and `∑`. We will have to make a choice.
--|
--|   Online discussions, such as https://math.stackexchange.com/q/185538/30839 seem to suggest that
--|   `∏` and `∑` should have the same precedence, and that this should be somewhere between `*` and
--|   `+`. The latter have precedence levels `70` and `65` respectively, and we therefore choose the
--|   level `67`.
--|   …
-- skip: a library note

/-! ## Tags of operations not declared in this module -/
