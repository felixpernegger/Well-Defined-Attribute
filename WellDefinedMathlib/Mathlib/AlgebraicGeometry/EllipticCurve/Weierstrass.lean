module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GCDMonoid.Finset
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Maps

/-!
# Well-definedness tags for `Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass`

Mirror of `Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def WeierstrassCurve.b₂.{u} {R : Type u} [CommRing R] (W : WeierstrassCurve R) : R
--|   The `b₂` coefficient of a Weierstrass curve.
-- total

--| def WeierstrassCurve.b₄.{u} {R : Type u} [CommRing R] (W : WeierstrassCurve R) : R
--|   The `b₄` coefficient of a Weierstrass curve.
-- total

--| def WeierstrassCurve.b₆.{u} {R : Type u} [CommRing R] (W : WeierstrassCurve R) : R
--|   The `b₆` coefficient of a Weierstrass curve.
-- total

--| def WeierstrassCurve.b₈.{u} {R : Type u} [CommRing R] (W : WeierstrassCurve R) : R
--|   The `b₈` coefficient of a Weierstrass curve.
-- total

--| def WeierstrassCurve.c₄.{u} {R : Type u} [CommRing R] (W : WeierstrassCurve R) : R
--|   The `c₄` coefficient of a Weierstrass curve.
-- total

--| def WeierstrassCurve.c₆.{u} {R : Type u} [CommRing R] (W : WeierstrassCurve R) : R
--|   The `c₆` coefficient of a Weierstrass curve.
-- total

--| def WeierstrassCurve.Δ.{u} {R : Type u} [CommRing R] (W : WeierstrassCurve R) : R
--|   The discriminant `Δ` of a Weierstrass curve. If `R` is a field, then this polynomial vanishes
--|   if and only if the cubic curve cut out by this equation is singular. Sometimes only defined up
--|   to sign in the literature; we choose the sign used by the LMFDB. For more discussion, see [the
--|   LMFDB page on discriminants](https://www.lmfdb.org/knowledge/show/ec.discriminant).
-- total

--| def WeierstrassCurve.map.{u, v} {R : Type u} [CommRing R] (W : WeierstrassCurve R)
--|    {A : Type v} [CommRing A] (f : R →+* A) : WeierstrassCurve A
--|   The Weierstrass curve mapped over a ring homomorphism `f : R →+* A`.
-- total

--| def WeierstrassCurve.baseChange.{u, v} {R : Type u} [CommRing R] (W : WeierstrassCurve R)
--|    (A : Type v) [CommRing A] [Algebra R A] : WeierstrassCurve A
--|   The Weierstrass curve base changed to an algebra `A` over `R`.
-- total

--| def WeierstrassCurve.twoTorsionPolynomial.{u} {R : Type u} [CommRing R]
--|    (W : WeierstrassCurve R) : Cubic R
--|   A cubic polynomial whose discriminant is a multiple of the Weierstrass curve discriminant. If
--|   `W` is an elliptic curve over a field `R` of characteristic different from 2, then its roots
--|   over a splitting field of `R` are precisely the `X`-coordinates of the non-zero 2-torsion
--|   points of `W`.
-- total

--| def WeierstrassCurve.Δ'.{u} {R : Type u} [CommRing R] (W : WeierstrassCurve R)
--|    [W.IsElliptic] : Rˣ
--|   The discriminant `Δ'` of an elliptic curve over `R`, which is given as a unit in `R`. Note
--|   that to prove two equal elliptic curves have the same `Δ'`, you need to use `simp_rw`, as `rw`
--|   cannot transfer instance `WeierstrassCurve.IsElliptic` automatically.
-- `[W.IsElliptic]` in the signature makes `Δ` a unit.
-- total

--| def WeierstrassCurve.j.{u} {R : Type u} [CommRing R] (W : WeierstrassCurve R)
--|    [W.IsElliptic] : R
--|   The j-invariant `j` of an elliptic curve, which is invariant under isomorphisms over `R`. Note
--|   that to prove two equal elliptic curves have the same `j`, you need to use `simp_rw`, as `rw`
--|   cannot transfer instance `WeierstrassCurve.IsElliptic` automatically.
-- `[W.IsElliptic]` in the signature makes `Δ` a unit.
-- total

/-! ## Tags of operations not declared in this module -/
