module

public import FormalConjecturesForMathlib.Data.Nat.Squarefree
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Data.Nat.Squarefree`

The tags that can first be stated in `FormalConjecturesForMathlib.Data.Nat.Squarefree` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Nat.squarefreePart (n : ℕ) : ℕ
--|   `n.squarefreePart` is the unique `a₀ : ℕ` such that `a₀` is squarefree and `n = a₀ * b ^ 2`,
--|   for some `b : ℕ`. At `0` this property is not well defined because `b` must be `0` and `a₀`
--|   can be any squarefree number; we give the junk value `1` at `n = 0` following the convention
--|   that the squarefree part of any square is `1`.
-- The docstring calls `squarefreePart 0 = 1` a junk value.
declare_well_defined (n : ℕ) : Nat.squarefreePart n if n ≠ 0

/-! ## Tags of operations not declared in this module -/
