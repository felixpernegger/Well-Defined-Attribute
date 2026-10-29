module

public import FormalConjecturesForMathlib.Algebra.Group.GrowthFunction
import all FormalConjecturesForMathlib.Algebra.Group.GrowthFunction
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.Data.Nat.Fib.Basic
public import WellDefinedMathlib.Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Algebra.Group.GrowthFunction`

Mirror of `FormalConjecturesForMathlib.Algebra.Group.GrowthFunction` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Algebra.Group.GrowthFunction`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def GromovPolynomialGrowth.CayleyBall.{u_1} {G : Type u_1} [Group G] (S : Set G) (n : ℕ) :
--|    Set G
--|   The `CayleyBall` is the ball of radius `n` in the Cayley graph of a group `G` with generating
--|   set `S`.
-- total

--| def GromovPolynomialGrowth.GrowthFunction.{u_1} {G : Type u_1} [Group G] (S : Set G)
--|    (n : ℕ) : ℕ
--|   The `GrowthFunction` of a group `G` with respect to a set `S` counts the number of group
--|   elements that can be reached by words of length at most `n` in `S`.
-- `Set.ncard`: junk `0` for an infinite ball (infinite `S` in an infinite group). Exact
-- condition; `S.Finite` suffices (`cayleyBall_finite`).
declare_well_defined {G : Type*} [Group G] (S : Set G) (n : ℕ) :
  GromovPolynomialGrowth.GrowthFunction S n if (GromovPolynomialGrowth.CayleyBall S n).Finite

--| def GromovPolynomialGrowth.HasPolynomialGrowth.{u_2} (G : Type u_2) [Group G] : Prop
--|   A group has polynomial growth if there exists a finite generating set whose growth function is
--|   bounded above by a polynomial.
-- total

--| def GromovPolynomialGrowth.HasSuperPolynomialGrowth.{u_2} (G : Type u_2) [Group G] : Prop
--|   A group has superpolynomial growth if there exists a finite generating set whose growth
--|   function eventually dominates every polynomial in the growth-function preorder, up to linearly
--|   rescaling the radius.
-- total

/-! ## Tags of operations not declared in this module -/
