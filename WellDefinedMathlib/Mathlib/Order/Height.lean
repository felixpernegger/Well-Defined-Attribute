module

public import Mathlib.Order.Height
import all Mathlib.Order.Height
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice
public import WellDefinedMathlib.Mathlib.Data.Set.Card

/-!
# Well-definedness tags for `Mathlib.Order.Height`

Mirror of `Mathlib.Order.Height` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Mathlib.Order.Height`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Set.chainHeight.{u_1} {α : Type u_1} (s : Set α) (r : α → α → Prop) : ℕ∞
--|   The maximal length of a chain in a set `s` with relation `r`.
-- The supremum of the cardinalities of chains in the complete lattice `ℕ∞` (`⊤` for unbounded
-- chains, `0` for the empty set, `chainHeight_of_isEmpty`): honest.
-- total

/-! ## Tags of operations not declared in this module -/
