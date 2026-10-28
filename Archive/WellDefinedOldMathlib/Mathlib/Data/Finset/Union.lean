import Mathlib.Data.Finset.Union
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Prod
import WellDefinedOldMathlib.Mathlib.Data.Finset.Image
import WellDefinedOldMathlib.Mathlib.Order.SetNotation

/-!
# Well-definedness tags for `Mathlib.Data.Finset.Union`

Mirror of `Mathlib.Data.Finset.Union` (see `Archive/scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Finset.Union`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Finset.disjiUnion.{u_1, u_2} {α : Type u_1} {β : Type u_2} (s : Finset α)
--|    (t : α → Finset β) (hf : (↑s).PairwiseDisjoint t) : Finset β
--|   `disjiUnion s f h` is the set such that `a ∈ disjiUnion s f` iff `a ∈ f i` for some `i ∈ s`.
--|   It is the same as `s.biUnion f`, but it does not require decidable equality on the type. The
--|   hypothesis ensures that the sets are disjoint.
-- total

--| def Finset.biUnion.{u_1, u_2} {α : Type u_1} {β : Type u_2} [DecidableEq β] (s : Finset α)
--|    (t : α → Finset β) : Finset β
--|   `Finset.biUnion s t` is the union of `t a` over `a ∈ s`.
--|
--|   (This was formerly `bind` due to the monad structure on types with `DecidableEq`.)
-- total

/-! ## Tags of operations not declared in this module -/
