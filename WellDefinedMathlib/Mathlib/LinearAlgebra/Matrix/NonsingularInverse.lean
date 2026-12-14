module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.Perm.Fin
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
public import WellDefinedMathlib.Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`

The tags that can first be stated in `Mathlib.LinearAlgebra.Matrix.NonsingularInverse` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| instance Matrix.inv.{u', v} {n : Type u'} {α : Type v} [Fintype n] [DecidableEq n]
--|    [CommRing α] : Inv (Matrix n n α)
-- Questionable: stated convention, `A⁻¹ = 0` if `A` is not invertible (`Matrix.inv`,
-- `Matrix.nonsing_inv_apply_not_isUnit`).
declare_well_defined {n α : Type*} [Fintype n] [DecidableEq n] [CommRing α]
    (A : Matrix n n α) : A⁻¹ if IsUnit A.det

/-! ## Tags of operations not declared in this module -/
