module

public import Mathlib.Data.Set.Card
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Finite

/-!
# Well-definedness tags for `Mathlib.Data.Set.Card`

The tags that can first be stated in `Mathlib.Data.Set.Card` (see `scripts/mirror.py`). The imports
and the `--|` lines (the signature and the docstring of the declaration tagged below them) are
generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Set.ncard.{u_1} {α : Type u_1} (s : Set α) : ℕ
--|   The cardinality of `s : Set α` . Has the junk value `0` if `s` is infinite
-- The docstring says `s.ncard = 0` for infinite `s`, but this is a junk value.
declare_well_defined {α : Type*} (s : Set α) : s.ncard if s.Finite by
  · exact h_wd.encard_lt_top.ne

/-! ## Tags of operations not declared in this module -/
