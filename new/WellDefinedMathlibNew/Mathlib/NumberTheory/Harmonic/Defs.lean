import Mathlib.NumberTheory.Harmonic.Defs
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlibNew.Mathlib.Data.Finset.Prod
import WellDefinedMathlibNew.Mathlib.Data.Rat.Init

/-!
# Well-definedness tags for `Mathlib.NumberTheory.Harmonic.Defs`

Mirror of `Mathlib.NumberTheory.Harmonic.Defs` (see `new/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.NumberTheory.Harmonic.Defs`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def harmonic : ℕ → ℚ
--|   The nth-harmonic number defined as a finset sum of consecutive reciprocals.
-- `harmonic 0 = 0` is the empty sum.
-- total

/-! ## Tags of operations not declared in this module -/
