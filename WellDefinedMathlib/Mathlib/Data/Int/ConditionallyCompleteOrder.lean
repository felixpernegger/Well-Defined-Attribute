module

public import Mathlib.Data.Int.ConditionallyCompleteOrder
public import WellDefinedMathlib.Core

/-!
# Well-definedness tags for `Mathlib.Data.Int.ConditionallyCompleteOrder`

Mirror of `Mathlib.Data.Int.ConditionallyCompleteOrder` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Data.Int.ConditionallyCompleteOrder`)
are generated; everything else is edited by hand. A tag goes below the checklist entry of its
head.
-/

@[expose] public section

open WellDefined

/-! ## Tags of operations not declared in this module -/

-- `ℤ` has neither `⊥` nor `⊤`, so the class tags of `ConditionallyCompleteLinearOrderBot` do not
-- apply; `sSup` and `sInf` are `0` for empty and unbounded sets (`Int.csSup_empty`,
-- `Int.csSup_of_not_bddAbove`), as on `ℝ`.
declare_well_defined (s : Set ℤ) : sSup s if [s.Nonempty, BddAbove s]

declare_well_defined (s : Set ℤ) : sInf s if [s.Nonempty, BddBelow s]

declare_well_defined {ι : Sort*} (f : ι → ℤ) : iSup f if
    [Nonempty ι, BddAbove (Set.range f)] by
  · have := h_wd_1
    exact Set.range_nonempty f

declare_well_defined {ι : Sort*} (f : ι → ℤ) : iInf f if
    [Nonempty ι, BddBelow (Set.range f)] by
  · have := h_wd_1
    exact Set.range_nonempty f
