module

public import Mathlib.Data.Finset.Sort
import all Mathlib.Data.Finset.Sort
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Max
public import WellDefinedMathlib.Mathlib.Data.Fintype.Card

/-!
# Well-definedness tags for `Mathlib.Data.Finset.Sort`

Mirror of `Mathlib.Data.Finset.Sort` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Finset.Sort`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.sort.{u_1} {α : Type u_1} (s : Finset α)
--|    (r : α → α → Prop := by exact fun a b => a ≤ b) [DecidableRel r] [IsTrans α r]
--|    [Std.Antisymm r] [Std.Total r] : List α
--|   `sort s` constructs a sorted list from the unordered set `s`. (Uses merge sort algorithm.)
-- total

--| def Finset.orderIsoOfFin.{u_1} {α : Type u_1} [LinearOrder α] (s : Finset α) {k : ℕ}
--|    (h : s.card = k) : Fin k ≃o ↥s
--|   Given a finset `s` of cardinality `k` in a linear order `α`, the map `orderIsoOfFin s h` is
--|   the increasing bijection between `Fin k` and `s` as an `OrderIso`. Here, `h` is a proof that
--|   the cardinality of `s` is `k`. We use this instead of an iso `Fin s.card ≃o s` to avoid
--|   casting issues in further uses of this function.
-- total

--| def Finset.orderEmbOfFin.{u_1} {α : Type u_1} [LinearOrder α] (s : Finset α) {k : ℕ}
--|    (h : s.card = k) : Fin k ↪o α
--|   Given a finset `s` of cardinality `k` in a linear order `α`, the map `orderEmbOfFin s h` is
--|   the increasing bijection between `Fin k` and `s` as an order embedding into `α`. Here, `h` is
--|   a proof that the cardinality of `s` is `k`. We use this instead of an embedding `Fin s.card ↪o
--|   α` to avoid casting issues in further uses of this function.
-- total

--| def Finset.orderEmbOfCardLe.{u_1} {α : Type u_1} [LinearOrder α] (s : Finset α) {k : ℕ}
--|    (h : k ≤ s.card) : Fin k ↪o α
--|   Given a finset `s` of size at least `k` in a linear order `α`, the map `orderEmbOfCardLe` is
--|   an order embedding from `Fin k` to `α` whose image is contained in `s`. Specifically, it maps
--|   `Fin k` to an initial segment of `s`.
-- total

--| def Fintype.orderIsoFinOfCardEq.{u_1} (α : Type u_1) [LinearOrder α] [Fintype α] {k : ℕ}
--|    (h : Fintype.card α = k) : Fin k ≃o α
--|   Given a `Fintype` `α` of cardinality `k`, the map `orderIsoFinOfCardEq s h` is the increasing
--|   bijection between `Fin k` and `α` as an `OrderIso`. Here, `h` is a proof that the cardinality
--|   of `α` is `k`. We use this instead of an iso `Fin (Fintype.card α) ≃o α` to avoid casting
--|   issues in further uses of this function.
-- total

/-! ## Tags of operations not declared in this module -/
