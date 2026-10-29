module

public import FormalConjecturesForMathlib.FieldTheory.MvRatFunc.Defs
import all FormalConjecturesForMathlib.FieldTheory.MvRatFunc.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
public import WellDefinedMathlib.Mathlib.Order.Filter.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Localization.FractionRing

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.FieldTheory.MvRatFunc.Defs`

Mirror of `FormalConjecturesForMathlib.FieldTheory.MvRatFunc.Defs` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.FieldTheory.MvRatFunc.Defs`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev MvRatFunc.{u_1, u_2} (σ : Type u_1) (K : Type u_2) [CommRing K] : Type (max u_2 u_1)
--|   The field of multivariate rational functions in variables indexed by `σ` over a commutative
--|   ring `K`, defined as the fraction field of the multivariate polynomial ring `MvPolynomial σ
--|   K`.
-- total

--| def IsDefined.{u_1, u_2} (σ : Type u_1) (K : Type u_2) [CommRing K] [IsDomain K]
--|    (g : MvRatFunc σ K) (x₀ : σ → K) : Prop
--|   A rational function $g$ is defined at a point $x_0$ if $g$ can be written as $p / q$ where $p,
--|   q$ are polynomials and $q(x_0) \neq 0$.
-- total

/-! ## Tags of operations not declared in this module -/
