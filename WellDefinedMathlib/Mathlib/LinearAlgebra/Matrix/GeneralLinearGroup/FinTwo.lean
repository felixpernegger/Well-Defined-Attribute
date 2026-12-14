module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Mathlib.Data.Finset.Density
public import WellDefinedMathlib.Mathlib.FieldTheory.Minpoly.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo`

The tags that can first be stated in `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Matrix.parabolicEigenvalue.{u_1} {K : Type u_1} [Field K]
--|    (m : Matrix (Fin 2) (Fin 2) K) : K
--|   The unique eigenvalue of a parabolic matrix (junk if `m` is not parabolic).
-- `(2 : K) ≠ 0` is added: in characteristic 2, `trace / 2 = 0` is not the eigenvalue (all lemmas
-- assume `NeZero (2 : K)`).
declare_well_defined {K : Type*} [Field K] (m : Matrix (Fin 2) (Fin 2) K) :
    m.parabolicEigenvalue if [m.IsParabolic, (2 : K) ≠ 0]

/-! ## Tags of operations not declared in this module -/
