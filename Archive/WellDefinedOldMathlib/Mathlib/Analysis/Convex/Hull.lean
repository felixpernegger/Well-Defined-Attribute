import Mathlib.Analysis.Convex.Hull
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Algebra.Equiv
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedOldMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedOldMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedOldMathlib.Mathlib.Data.Finsupp.Basic
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import WellDefinedOldMathlib.Mathlib.Order.OrderIsoNat

/-!
# Well-definedness tags for `Mathlib.Analysis.Convex.Hull`

Mirror of `Mathlib.Analysis.Convex.Hull` (see `Archive/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Analysis.Convex.Hull`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def convexHull.{u_1, u_2} (𝕜 : Type u_1) {E : Type u_2} [Semiring 𝕜] [PartialOrder 𝕜]
--|    [AddCommMonoid E] [Module 𝕜 E] : ClosureOperator (Set E)
--|   The convex hull of a set `s` is the minimal convex set that includes `s`.
-- total

/-! ## Tags of operations not declared in this module -/
