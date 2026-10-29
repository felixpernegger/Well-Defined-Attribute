module

public import Mathlib.Analysis.Convex.Hull
import all Mathlib.Analysis.Convex.Hull
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Equiv
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
public import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat

/-!
# Well-definedness tags for `Mathlib.Analysis.Convex.Hull`

Mirror of `Mathlib.Analysis.Convex.Hull` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Analysis.Convex.Hull`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def convexHull.{u_1, u_2} (𝕜 : Type u_1) {E : Type u_2} [Semiring 𝕜] [PartialOrder 𝕜]
--|    [AddCommMonoid E] [Module 𝕜 E] : ClosureOperator (Set E)
--|   The convex hull of a set `s` is the minimal convex set that includes `s`.
-- total

/-! ## Tags of operations not declared in this module -/
