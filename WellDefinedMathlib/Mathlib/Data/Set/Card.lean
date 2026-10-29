module

public import Mathlib.Data.Set.Card
import all Mathlib.Data.Set.Card
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Finite

/-!
# Well-definedness tags for `Mathlib.Data.Set.Card`

Mirror of `Mathlib.Data.Set.Card` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Mathlib.Data.Set.Card`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Set.encard.{u_1} {α : Type u_1} (s : Set α) : ℕ∞
--|   The cardinality of a set as a term in `ℕ∞`
-- total

--| def Set.ncard.{u_1} {α : Type u_1} (s : Set α) : ℕ
--|   The cardinality of `s : Set α` . Has the junk value `0` if `s` is infinite
-- The docstring says `s.ncard = 0` for infinite `s`, but this is a junk value.
declare_well_defined {α : Type*} (s : Set α) : s.ncard if s.Finite by
  · exact h_wd.encard_lt_top.ne

/-! ## Tags of operations not declared in this module -/
