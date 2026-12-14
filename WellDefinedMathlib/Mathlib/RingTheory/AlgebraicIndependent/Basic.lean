module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Multiplicity
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Finite
public import WellDefinedMathlib.Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# Well-definedness tags for `Mathlib.RingTheory.AlgebraicIndependent.Basic`

The tags that can first be stated in `Mathlib.RingTheory.AlgebraicIndependent.Basic` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Algebra.trdeg.{v, u_2} (R : Type u_2) (A : Type v) [CommRing R] [CommRing A]
--|    [Algebra R A] : Cardinal.{v}
--|   The transcendence degree of a commutative algebra `A` over a commutative ring `R` is defined
--|   to be the maximal cardinality of an `R`-algebraically independent set in `A`.
-- Questionable: the supremum over algebraically independent sets is `0` when there
-- is none, i.e. when `algebraMap R A` is not injective (`trdeg_eq_zero_of_not_injective`).
declare_well_defined (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
  Algebra.trdeg R A if Function.Injective (algebraMap R A) by
  · exact ⟨Cardinal.mk A, by rintro _ ⟨s, rfl⟩; exact Cardinal.mk_set_le _⟩

/-! ## Tags of operations not declared in this module -/
