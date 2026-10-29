module

public import FormalConjecturesForMathlib.Order.Unimodular
import all FormalConjecturesForMathlib.Order.Unimodular
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Data.PNat.Notation
public import WellDefinedMathlib.Mathlib.Order.SetNotation
public import WellDefinedMathlib.Mathlib.Order.TypeTags

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Order.Unimodular`

Mirror of `FormalConjecturesForMathlib.Order.Unimodular` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Order.Unimodular`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def UnimodularOn (f : ℕ → ℝ) (a : ℕ) : Prop
--|   `f` is unimodular on `(a, ∞)` if it increases until some point `M > a` and decreases
--|   thereafter.
-- total

/-! ## Tags of operations not declared in this module -/
