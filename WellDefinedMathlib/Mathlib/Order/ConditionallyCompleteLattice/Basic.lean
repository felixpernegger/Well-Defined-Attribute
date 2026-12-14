module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Set.Operations
public import WellDefinedMathlib.Mathlib.Logic.Function.Iterate

/-!
# Well-definedness tags for `Mathlib.Order.ConditionallyCompleteLattice.Basic`

The tags that can first be stated in `Mathlib.Order.ConditionallyCompleteLattice.Basic` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

/-! ## Tags of operations not declared in this module -/

-- With `⊥`, `sSup ∅ = ⊥` is the honest least upper bound and every set is bounded below; without
-- `⊤`, `sInf ∅` has no greatest lower bound (`Nat.sInf_empty : sInf ∅ = 0` is junk). The
-- conditions are the hypotheses of Mathlib's lemmas (`le_csSup`, `Nat.sInf_mem`).
-- trusted: no value (an operation of a class)
declare_well_defined trusted {α : Type*} [ConditionallyCompleteLinearOrderBot α] (s : Set α) :
  sSup s if [BddAbove s]

-- trusted: no value (an operation of a class)
declare_well_defined trusted {α : Type*} [ConditionallyCompleteLinearOrderBot α] (s : Set α) :
  sInf s if [s.Nonempty]

-- Indexed suprema and infima, as `sSup` and `sInf`.
declare_well_defined {α : Type*} {ι : Sort*} [ConditionallyCompleteLinearOrderBot α]
    (f : ι → α) :
  iSup f if [BddAbove (Set.range f)]

declare_well_defined {α : Type*} {ι : Sort*} [ConditionallyCompleteLinearOrderBot α]
    (f : ι → α) :
  iInf f if [Nonempty ι] by
  have := h_wd
  exact Set.range_nonempty f
