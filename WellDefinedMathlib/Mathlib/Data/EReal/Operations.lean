module

public import Mathlib.Data.EReal.Operations
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.EReal.Basic

/-!
# Well-definedness tags for `Mathlib.Data.EReal.Operations`

The tags that can first be stated in `Mathlib.Data.EReal.Operations` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

/-! ## Tags of operations not declared in this module -/


-- Questionable: `⊤ - ⊤ = ⊥` and `⊥ - ⊥ = ⊥` (via `⊤ + ⊥ = ⊥`) are documented, but
-- they are indeterminate forms.
declare_well_defined (a b : EReal) : a - b if [a = ⊤ → b ≠ ⊤, a = ⊥ → b ≠ ⊥]
