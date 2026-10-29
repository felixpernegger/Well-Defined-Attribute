module

public import Mathlib.Data.List.Intervals
import all Mathlib.Data.List.Intervals
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.List.Defs
public import WellDefinedMathlib.Mathlib.Data.Set.Operations
public import WellDefinedMathlib.Mathlib.Logic.Equiv.Defs
public import WellDefinedMathlib.Mathlib.Logic.Function.Iterate

/-!
# Well-definedness tags for `Mathlib.Data.List.Intervals`

Mirror of `Mathlib.Data.List.Intervals` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.List.Intervals`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def List.Ico (n m : ℕ) : List ℕ
--|   `Ico n m` is the list of natural numbers `n ≤ x < m`. (Ico stands for "interval, closed-
--|   open".)
--|
--|   See also `Mathlib/Order/Interval/Basic.lean` for modelling intervals in general preorders, as
--|   well as sibling definitions alongside it such as `Set.Ico`, `Multiset.Ico` and `Finset.Ico`
--|   for sets, multisets and finite sets respectively.
-- `[]` for `m ≤ n` is the empty interval.
-- total

/-! ## Tags of operations not declared in this module -/
