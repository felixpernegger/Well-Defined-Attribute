import FormalConjecturesForMathlib.Order.Unimodular
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Field.Defs
import WellDefinedMathlibNew.Mathlib.Algebra.GroupWithZero.WithZero
import WellDefinedMathlibNew.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedMathlibNew.Mathlib.Data.NNRat.Defs
import WellDefinedMathlibNew.Mathlib.Data.Nat.Find
import WellDefinedMathlibNew.Mathlib.Data.PNat.Notation
import WellDefinedMathlibNew.Mathlib.Order.SetNotation
import WellDefinedMathlibNew.Mathlib.Order.TypeTags

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Order.Unimodular`

Mirror of `FormalConjecturesForMathlib.Order.Unimodular` (see `new/scripts/mirror.py`). The imports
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
