module

public import Mathlib.Data.Multiset.Count
import all Mathlib.Data.Multiset.Count
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Multiset.Defs

/-!
# Well-definedness tags for `Mathlib.Data.Multiset.Count`

Mirror of `Mathlib.Data.Multiset.Count` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Multiset.Count`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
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

--| def Multiset.count.{u_1} {α : Type u_1} [DecidableEq α] (a : α) : Multiset α → ℕ
--|   `count a s` is the multiplicity of `a` in `s`.
-- `0` for non-members is the honest count.
-- total

/-! ## Tags of operations not declared in this module -/
