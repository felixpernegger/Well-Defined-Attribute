module

public import Mathlib.Algebra.Lie.SerreConstruction
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.Exponent
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Well-definedness tags for `Mathlib.Algebra.Lie.SerreConstruction`

The tags that can first be stated in `Mathlib.Algebra.Lie.SerreConstruction` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Matrix.ToLieAlgebra.{u, v} (R : Type u) {B : Type v} [CommRing R] (CM : Matrix B B ℤ)
--|    [DecidableEq B] : Type (max (max v u) u v)
--|   The Lie algebra corresponding to a Cartan matrix.
--|
--|   Note that it is defined for any matrix of integers. Its value for non-Cartan matrices should
--|   be regarded as junk.
-- Questionable: the value is a type, and `Matrix.IsFiniteCartan` (needs an extra `[Fintype B]`) is
-- a guess for "Cartan matrix"; generalized (Kac–Moody) Cartan matrices are excluded.
declare_well_defined (R : Type*) [CommRing R] {B : Type*} [Fintype B] [DecidableEq B]
    (CM : Matrix B B ℤ) :
    Matrix.ToLieAlgebra R CM if CM.IsFiniteCartan

--| abbrev CartanMatrix.dₙ.{u_1} (R : Type u_1) [CommRing R] (n : ℕ) : Type u_1
--|   The Lie algebra of type Dₙ, isomorphic to so(2n). Requires n ≥ 4 for non-degenerate behavior.
-- Questionable: the docstring requires `n ≥ 4`. `D 2` and `D 3` still give
-- `so(4)` and `so(6)`; only `D 1 = A 1` gives `sl₂` instead of the abelian `so(2)`.
-- trusted: hard, needs that the Cartan matrix `D n` is of finite type (not in Mathlib)
declare_well_defined trusted (R : Type*) [CommRing R] (n : ℕ) : CartanMatrix.dₙ R n if 4 ≤ n

/-! ## Tags of operations not declared in this module -/
