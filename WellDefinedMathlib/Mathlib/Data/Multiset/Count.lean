module

public import Mathlib.Data.Multiset.Count
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.List.Defs
public import WellDefinedMathlib.Mathlib.Data.Set.Operations
public import WellDefinedMathlib.Mathlib.Logic.Function.Iterate

/-!
# Well-definedness tags for `Mathlib.Data.Multiset.Count`

The tags that can first be stated in `Mathlib.Data.Multiset.Count` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Multiset.countP.{u_1} {α : Type u_1} (p : α → Prop) [DecidablePred p]
--|    (s : Multiset α) : ℕ
--|   `countP p s` counts the number of elements of `s` (with multiplicity) that satisfy `p`.
-- `p` is only applied to the elements of `s`.
-- trusted: delegation, the body lifts `List.countP p` to the quotient, which needs `p` on every
-- list, not only on the elements of `s`
declare_well_defined trusted {α : Type*} (p : α → Prop) [DecidablePred p] (s : Multiset α) :
  Multiset.countP p s if ∀ x ∈ s, DefinedAt (p x)

/-! ## Tags of operations not declared in this module -/
