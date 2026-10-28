import Mathlib.Combinatorics.Schnirelmann
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Order.Archimedean.Real.Basic
import WellDefinedOldMathlib.Mathlib.Data.Nat.Prime.Defs
import WellDefinedOldMathlib.Mathlib.Order.Interval.Multiset

/-!
# Well-definedness tags for `Mathlib.Combinatorics.Schnirelmann`

Mirror of `Mathlib.Combinatorics.Schnirelmann` (see `Archive/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Combinatorics.Schnirelmann`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def schnirelmannDensity (A : Set ℕ) [DecidablePred fun x ↦ x ∈ A] : ℝ
--|   The Schnirelmann density is defined as the infimum of $|A ∩ {1, ..., n}| / n$ as n ranges over
--|   the positive naturals.
-- An infimum over the positive naturals (nonempty, bounded below by `0`); `0` for `1 ∉ A`
-- is a theorem, not junk.
-- total

/-! ## Tags of operations not declared in this module -/
