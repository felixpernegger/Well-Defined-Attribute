module

public import Mathlib.Data.Int.ConditionallyCompleteOrder
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Data.Set.Operations
public import WellDefinedMathlib.Mathlib.Logic.Function.Iterate

/-!
# Well-definedness tags for `Mathlib.Data.Int.ConditionallyCompleteOrder`

The tags that can first be stated in `Mathlib.Data.Int.ConditionallyCompleteOrder` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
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
