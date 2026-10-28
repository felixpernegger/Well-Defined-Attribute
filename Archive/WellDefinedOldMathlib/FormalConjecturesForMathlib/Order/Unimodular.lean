import FormalConjecturesForMathlib.Order.Unimodular
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Field.Defs
import WellDefinedOldMathlib.Mathlib.Algebra.GroupWithZero.WithZero
import WellDefinedOldMathlib.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedOldMathlib.Mathlib.Data.NNRat.Defs
import WellDefinedOldMathlib.Mathlib.Data.Nat.Find
import WellDefinedOldMathlib.Mathlib.Data.PNat.Notation
import WellDefinedOldMathlib.Mathlib.Order.SetNotation
import WellDefinedOldMathlib.Mathlib.Order.TypeTags

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Order.Unimodular`

Mirror of `FormalConjecturesForMathlib.Order.Unimodular` (see `Archive/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Order.Unimodular`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| def UnimodularOn (f : ℕ → ℝ) (a : ℕ) : Prop
--|   `f` is unimodular on `(a, ∞)` if it increases until some point `M > a` and decreases
--|   thereafter.
-- total

/-! ## Tags of operations not declared in this module -/
