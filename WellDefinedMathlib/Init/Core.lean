module

public import Init.Core
public import WellDefined
public import WellDefinedMathlib.Init.Prelude

/-!
# Well-definedness tags for `Init.Core`

The tags that can first be stated in `Init.Core` (see `scripts/mirror.py`). The imports and the
`--|` lines (the signature and the docstring of the declaration tagged below them) are generated;
everything else is written by hand.
-/

@[expose] public section

open WellDefined

-- `∃ x, p x` is meaningful when its truth value does not depend on junk values: `p x` is well
-- defined for every `x`, or it is well defined and holds for some `x` (the strong Kleene `∃`, the
-- operator `D` of Event-B). A false `∃ x, p x` with a `p` that is not well defined everywhere is
-- not: it is false only for the junk values Lean happens to choose (`∃ m, 10 / m = 11`).
-- `Exists` is an inductive type, which has no entry.
-- trusted: no value (an inductive type)
declare_well_defined trusted {α : Sort _} (p : α → Prop) :
    Exists p if [(∀ x, DefinedAt (p x)) ∨ ∃ x, DefinedAt (p x) ∧ p x]

/-! ## Tags of operations not declared in this module -/
