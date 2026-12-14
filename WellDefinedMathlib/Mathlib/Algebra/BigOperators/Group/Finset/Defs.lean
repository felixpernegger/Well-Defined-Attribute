module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Image

/-!
# Well-definedness tags for `Mathlib.Algebra.BigOperators.Group.Finset.Defs`

The tags that can first be stated in `Mathlib.Algebra.BigOperators.Group.Finset.Defs` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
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

/-! ## Tags of operations not declared in this module -/
