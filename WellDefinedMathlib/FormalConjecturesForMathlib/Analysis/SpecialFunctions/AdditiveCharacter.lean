module

public import FormalConjecturesForMathlib.Analysis.SpecialFunctions.AdditiveCharacter
import all FormalConjecturesForMathlib.Analysis.SpecialFunctions.AdditiveCharacter
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Complex.Log
public import WellDefinedMathlib.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import WellDefinedMathlib.Mathlib.Topology.FiberBundle.Trivialization

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Analysis.SpecialFunctions.AdditiveCharacter`

Mirror of `FormalConjecturesForMathlib.Analysis.SpecialFunctions.AdditiveCharacter` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Analysis.SpecialFunctions.AdditiveCharacter`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def additiveChar (x : ℝ) : ℂ
--|   The additive character `e(x) = e ^ (2 * π * i * x)`, a shorthand used across several
--|   exponential-sum problems.
-- total

/-! ## Tags of operations not declared in this module -/
