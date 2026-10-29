module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import WellDefinedMathlib.Mathlib.FieldTheory.Minpoly.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Well-definedness tags for `Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic`

Mirror of `Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev WeierstrassCurve.Affine.{r} (R : Type r) : Type r
--|   An abbreviation for a Weierstrass curve in affine coordinates.
-- total

--| abbrev WeierstrassCurve.toAffine.{r} {R : Type r} (W : WeierstrassCurve R) :
--|    WeierstrassCurve.Affine R
--|   The conversion from a Weierstrass curve to affine coordinates.
-- total

--| def WeierstrassCurve.Affine.polynomial.{r} {R : Type r} [CommRing R]
--|    (W : WeierstrassCurve.Affine R) : Polynomial (Polynomial R)
--|   The polynomial `W(X, Y) := Y² + a₁XY + a₃Y - (X³ + a₂X² + a₄X + a₆)` associated to a
--|   Weierstrass curve `W` over a ring `R` in affine coordinates.
--|
--|   For ease of polynomial manipulation, this is represented as a term of type `R[X][X]`, where
--|   the inner variable represents `X` and the outer variable represents `Y`. For clarity, the
--|   alternative notations `Y` and `R[X][Y]` are provided in the `Polynomial.Bivariate` scope to
--|   represent the outer variable and the bivariate polynomial ring `R[X][X]` respectively.
-- total

--| def WeierstrassCurve.Affine.Equation.{r} {R : Type r} [CommRing R]
--|    (W : WeierstrassCurve.Affine R) (x y : R) : Prop
--|   The proposition that an affine point `(x, y)` lies in a Weierstrass curve `W`.
--|
--|   In other words, it satisfies the Weierstrass equation `W(X, Y) = 0`.
-- total

--| def WeierstrassCurve.Affine.polynomialX.{r} {R : Type r} [CommRing R]
--|    (W : WeierstrassCurve.Affine R) : Polynomial (Polynomial R)
--|   The partial derivative `W_X(X, Y)` with respect to `X` of the polynomial `W(X, Y)` associated
--|   to a Weierstrass curve `W` in affine coordinates.
-- total

--| def WeierstrassCurve.Affine.polynomialY.{r} {R : Type r} [CommRing R]
--|    (W : WeierstrassCurve.Affine R) : Polynomial (Polynomial R)
--|   The partial derivative `W_Y(X, Y)` with respect to `Y` of the polynomial `W(X, Y)` associated
--|   to a Weierstrass curve `W` in affine coordinates.
-- total

--| def WeierstrassCurve.Affine.Nonsingular.{r} {R : Type r} [CommRing R]
--|    (W : WeierstrassCurve.Affine R) (x y : R) : Prop
--|   The proposition that an affine point `(x, y)` on a Weierstrass curve `W` is nonsingular.
--|
--|   In other words, either `W_X(x, y) ≠ 0` or `W_Y(x, y) ≠ 0`.
--|
--|   Note that this definition is only mathematically accurate for fields.
-- total

--| abbrev WeierstrassCurve.Affine.map.{r, s} {R : Type r} [CommRing R]
--|    (W : WeierstrassCurve.Affine R) {S : Type s} [CommRing S] (f : R →+* S) :
--|    WeierstrassCurve.Affine S
--|   The Weierstrass curve in affine coordinates mapped over a ring homomorphism `f : R →+* S`.
-- total

--| abbrev WeierstrassCurve.Affine.baseChange.{r, s} {R : Type r} [CommRing R]
--|    (W : WeierstrassCurve.Affine R) (S : Type s) [CommRing S] [Algebra R S] :
--|    WeierstrassCurve.Affine S
--|   The Weierstrass curve in affine coordinates base changed to an algebra `S` over `R`.
-- total

/-! ## Tags of operations not declared in this module -/
