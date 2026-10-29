module

public import Mathlib.Data.Finset.Dedup
import all Mathlib.Data.Finset.Dedup
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Multiset.Filter

/-!
# Well-definedness tags for `Mathlib.Data.Finset.Dedup`

Mirror of `Mathlib.Data.Finset.Dedup` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Finset.Dedup`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Multiset.toFinset.{u_1} {α : Type u_1} [DecidableEq α] (s : Multiset α) : Finset α
--|   `toFinset s` removes duplicates from the multiset `s` to produce a finset.
-- total

--| def List.toFinset.{u_1} {α : Type u_1} [DecidableEq α] (l : List α) : Finset α
--|   `toFinset l` removes duplicates from the list `l` to produce a finset.
-- total

--| def Finset.toList.{u_1} {α : Type u_1} (s : Finset α) : List α
--|   Produce a list of the elements in the finite set using choice.
-- total

/-! ## Tags of operations not declared in this module -/
