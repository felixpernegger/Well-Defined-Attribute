module

public import FormalConjecturesForMathlib.Data.Nat.PerfectPower
import all FormalConjecturesForMathlib.Data.Nat.PerfectPower
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.Data.Nat.Fib.Basic
public import WellDefinedMathlib.Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Data.Nat.PerfectPower`

Mirror of `FormalConjecturesForMathlib.Data.Nat.PerfectPower` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Data.Nat.PerfectPower`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.IsPerfectPower (n : ℕ) : Prop
--|   A [perfect power](https://en.wikipedia.org/wiki/Perfect_power) is a natural number that is a
--|   product of equal natural factors, or, in other words, an integer that can be expressed as a
--|   square or a higher integer power of another integer greater than one. More formally, $n$ is a
--|   perfect power if there exist natural numbers $m > 1$, and $k > 1$ such that $m ^ k = n$. In
--|   this case, $n$ may be called a perfect $k$th power. If $k = 2$ or $k = 3$, then $n$ is called
--|   a perfect square or perfect cube, respectively.
-- total

/-! ## Tags of operations not declared in this module -/
