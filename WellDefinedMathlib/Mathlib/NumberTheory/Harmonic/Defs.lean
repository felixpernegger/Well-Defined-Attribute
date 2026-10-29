module

public import Mathlib.NumberTheory.Harmonic.Defs
import all Mathlib.NumberTheory.Harmonic.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Data.Finset.Prod
public import WellDefinedMathlib.Mathlib.Data.Rat.Init

/-!
# Well-definedness tags for `Mathlib.NumberTheory.Harmonic.Defs`

Mirror of `Mathlib.NumberTheory.Harmonic.Defs` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.NumberTheory.Harmonic.Defs`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def harmonic : ℕ → ℚ
--|   The nth-harmonic number defined as a finset sum of consecutive reciprocals.
-- `harmonic 0 = 0` is the empty sum.
-- total

/-! ## Tags of operations not declared in this module -/
