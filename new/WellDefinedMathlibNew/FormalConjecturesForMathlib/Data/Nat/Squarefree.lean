import FormalConjecturesForMathlib.Data.Nat.Squarefree
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import WellDefinedMathlibNew.Mathlib.Analysis.SpecialFunctions.Pow.Real
import WellDefinedMathlibNew.Mathlib.Data.Nat.Fib.Basic
import WellDefinedMathlibNew.Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Data.Nat.Squarefree`

Mirror of `FormalConjecturesForMathlib.Data.Nat.Squarefree` (see `new/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Data.Nat.Squarefree`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.squarefreePart (n : ℕ) : ℕ
--|   `n.squarefreePart` is the unique `a₀ : ℕ` such that `a₀` is squarefree and `n = a₀ * b ^ 2`,
--|   for some `b : ℕ`. At `0` this property is not well defined because `b` must be `0` and `a₀`
--|   can be any squarefree number; we give the junk value `1` at `n = 0` following the convention
--|   that the squarefree part of any square is `1`.
-- The docstring calls `squarefreePart 0 = 1` a junk value.
declare_well_defined (n : ℕ) : Nat.squarefreePart n if n ≠ 0

--| def Nat.squarePart (n : ℕ) : ℕ
--|   The square part is the value of `b ^ 2` in the squarefree decomposition of `n = a₀ * b ^ 2`.
-- `squarePart 0 = 0` is the honest `b ^ 2` (`0 = a₀ * b ^ 2` forces `b = 0`).
-- total

/-! ## Tags of operations not declared in this module -/
