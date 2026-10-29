module

public import FormalConjecturesForMathlib.NumberTheory.DiophantineApproximation.ZNumber
import all FormalConjecturesForMathlib.NumberTheory.DiophantineApproximation.ZNumber
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.DiophantineApproximation.ZNumber`

Mirror of `FormalConjecturesForMathlib.NumberTheory.DiophantineApproximation.ZNumber` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.DiophantineApproximation.ZNumber`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def IsZNumber (ξ : ℝ) : Prop
--|   A **Z-number** is a positive real number `ξ` such that the fractional part of `ξ (3/2)^n` lies
--|   in `[0, 1/2)` for every positive integer `n`.
-- total

/-! ## Tags of operations not declared in this module -/
