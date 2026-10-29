module

public import Mathlib.Data.Multiset.Filter
import all Mathlib.Data.Multiset.Filter
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Multiset.MapFold
public import WellDefinedMathlib.Mathlib.Logic.Embedding.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Multiset.Filter`

Mirror of `Mathlib.Data.Multiset.Filter` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Multiset.Filter`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Multiset.filter.{u_1} {α : Type u_1} (p : α → Prop) [DecidablePred p]
--|    (s : Multiset α) : Multiset α
--|   `Filter p s` returns the elements in `s` (with the same multiplicities) which satisfy `p`, and
--|   removes the rest.
-- total

--| def Multiset.filterMap.{v, u_1} {α : Type u_1} {β : Type v} (f : α → Option β)
--|    (s : Multiset α) : Multiset β
--|   `filterMap f s` is a combination filter/map operation on `s`. The function `f : α → Option β`
--|   is applied to each element of `s`; if `f a` is `some b` then `b` is added to the result,
--|   otherwise `a` is removed from the resulting multiset.
-- total

--| def Multiset.mapEmbedding.{v, u_1} {α : Type u_1} {β : Type v} (f : α ↪ β) :
--|    Multiset α ↪o Multiset β
--|   Associate to an embedding `f` from `α` to `β` the order embedding that maps a multiset to its
--|   image under `f`.
-- total

/-! ## Tags of operations not declared in this module -/
