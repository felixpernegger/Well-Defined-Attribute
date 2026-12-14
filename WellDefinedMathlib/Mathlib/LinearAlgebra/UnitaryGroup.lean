module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.UnitaryGroup`

The tags that can first be stated in `Mathlib.LinearAlgebra.UnitaryGroup` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Matrix.specialUnitaryGroup.{u, v} (n : Type u) [DecidableEq n] [Fintype n]
--|    (α : Type v) [CommRing α] [StarRing α] : Submonoid (Matrix n n α)
--|   `Matrix.specialUnitaryGroup` is the group of unitary `n` by `n` matrices where the determinant
--|   is 1. (This definition is only correct if 2 is invertible.)
-- Questionable: the docstring says "This definition is only correct if 2 is
-- invertible", but `det = 1` is the usual definition of `SU` in every characteristic.
declare_well_defined (n : Type*) [DecidableEq n] [Fintype n] (α : Type*) [CommRing α]
    [StarRing α] :
  Matrix.specialUnitaryGroup n α if IsUnit (2 : α)

--| abbrev Matrix.specialOrthogonalGroup.{u, v} (n : Type u) [DecidableEq n] [Fintype n]
--|    (R : Type v) [CommRing R] : Submonoid (Matrix n n R)
--|   `Matrix.specialOrthogonalGroup n` is the group of orthogonal `n` by `n` where the determinant
--|   is one. (This definition is only correct if 2 is invertible.)
-- The docstring: "This definition is only correct if 2 is invertible." (In characteristic
-- 2, `det A = ±1 = 1` for every orthogonal `A`, so this is the whole orthogonal group.)
declare_well_defined (n : Type*) [DecidableEq n] [Fintype n] (R : Type*) [CommRing R] :
  Matrix.specialOrthogonalGroup n R if IsUnit (2 : R)

/-! ## Tags of operations not declared in this module -/
