module

public import Mathlib.Data.Finset.Union
import all Mathlib.Data.Finset.Union
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Group.Prod
public import WellDefinedMathlib.Mathlib.Data.Finset.Image
public import WellDefinedMathlib.Mathlib.Order.SetNotation

/-!
# Well-definedness tags for `Mathlib.Data.Finset.Union`

Mirror of `Mathlib.Data.Finset.Union` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Finset.Union`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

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
