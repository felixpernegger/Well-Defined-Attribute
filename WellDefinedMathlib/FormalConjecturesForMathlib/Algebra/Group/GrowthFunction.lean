module

public import FormalConjecturesForMathlib.Algebra.Group.GrowthFunction
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Algebra.Group.GrowthFunction`

The tags that can first be stated in `FormalConjecturesForMathlib.Algebra.Group.GrowthFunction` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def GromovPolynomialGrowth.GrowthFunction.{u_1} {G : Type u_1} [Group G] (S : Set G)
--|    (n : ℕ) : ℕ
--|   The `GrowthFunction` of a group `G` with respect to a set `S` counts the number of group
--|   elements that can be reached by words of length at most `n` in `S`.
-- `Set.ncard`: junk `0` for an infinite ball (infinite `S` in an infinite group). Exact
-- condition; `S.Finite` suffices (`cayleyBall_finite`).
declare_well_defined {G : Type*} [Group G] (S : Set G) (n : ℕ) :
  GromovPolynomialGrowth.GrowthFunction S n if (GromovPolynomialGrowth.CayleyBall S n).Finite

/-! ## Tags of operations not declared in this module -/
