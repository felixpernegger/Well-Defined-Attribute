module

public import Mathlib.Data.Finset.Filter
import all Mathlib.Data.Finset.Filter
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Multiset.Filter

/-!
# Well-definedness tags for `Mathlib.Data.Finset.Filter`

Mirror of `Mathlib.Data.Finset.Filter` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Finset.Filter`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.filter.{u_1} {α : Type u_1} (p : α → Prop) [DecidablePred p] (s : Finset α) :
--|    Finset α
--|   `Finset.filter p s` is the set of elements of `s` that satisfy `p`.
--|
--|   For example, one can use `s.filter (· ∈ t)` to get the intersection of `s` with `t : Set α` as
--|   a `Finset α` (when a `DecidablePred (· ∈ t)` instance is available).
-- `{x ∈ s | p x}` only evaluates `p` on the elements of `s`.
-- trusted: delegation, the body needs `DefinedAt (p x)` for all `x`, the tag gives it for `x ∈ s`
declare_well_defined trusted {α : Type*} (p : α → Prop) [DecidablePred p] (s : Finset α) :
  s.filter p if ∀ x ∈ s, DefinedAt (p x)

/-! ## Tags of operations not declared in this module -/

