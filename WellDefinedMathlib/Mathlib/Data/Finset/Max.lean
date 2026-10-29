module

public import Mathlib.Data.Finset.Max
import all Mathlib.Data.Finset.Max
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Lattice.Fold

/-!
# Well-definedness tags for `Mathlib.Data.Finset.Max`

Mirror of `Mathlib.Data.Finset.Max` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Finset.Max`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.max.{u_1} {α : Type u_1} [LinearOrder α] (s : Finset α) : WithBot α
--|   Let `s` be a finset in a linear order. Then `s.max` is the maximum of `s` if `s` is not empty,
--|   and `⊥` otherwise. It belongs to `WithBot α`. If you want to get an element of `α`, see
--|   `s.max'`.
-- `max ∅ = ⊥` in `WithBot α`, as documented: an honest value.
-- total

--| def Finset.min.{u_1} {α : Type u_1} [LinearOrder α] (s : Finset α) : WithTop α
--|   Let `s` be a finset in a linear order. Then `s.min` is the minimum of `s` if `s` is not empty,
--|   and `⊤` otherwise. It belongs to `WithTop α`. If you want to get an element of `α`, see
--|   `s.min'`.
-- `min ∅ = ⊤` in `WithTop α`, as documented: an honest value.
-- total

--| def Finset.max'.{u_1} {α : Type u_1} [LinearOrder α] (s : Finset α) (H : s.Nonempty) : α
--|   Given a nonempty finset `s` in a linear order `α`, then `s.max' H` is its maximum, as an
--|   element of `α`, where `H` is a proof of nonemptiness. Without this assumption, use instead
--|   `s.max`, taking values in `WithBot α`.
-- total

--| def Finset.min'.{u_1} {α : Type u_1} [LinearOrder α] (s : Finset α) (H : s.Nonempty) : α
--|   Given a nonempty finset `s` in a linear order `α`, then `s.min' H` is its minimum, as an
--|   element of `α`, where `H` is a proof of nonemptiness. Without this assumption, use instead
--|   `s.min`, taking values in `WithTop α`.
-- total

/-! ## Tags of operations not declared in this module -/
