module

public import Mathlib.Data.Finset.Prod
import all Mathlib.Data.Finset.Prod
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Card
public import WellDefinedMathlib.Mathlib.Data.Finset.Union
public import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Finset.Prod`

Mirror of `Mathlib.Data.Finset.Prod` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Finset.Prod`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.product.{u_1, u_2} {α : Type u_1} {β : Type u_2} (s : Finset α)
--|    (t : Finset β) : Finset (α × β)
--|   `product s t` is the set of pairs `(a, b)` such that `a ∈ s` and `b ∈ t`.
-- total

--| instance Finset.instSProd.{u_1, u_2} {α : Type u_1} {β : Type u_2} :
--|    SProd (Finset α) (Finset β) (Finset (α × β))

--| def Equiv.Finset.prod.{u_1, u_2} {α : Type u_1} {β : Type u_2} (s : Finset α)
--|    (t : Finset β) : ↥(s ×ˢ t) ≃ ↥s × ↥t
--|   The product `s ×ˢ t` of two finsets, viewed as a subtype, is equivalent to the product of the
--|   subtypes `s × t`. The `Finset` analogue of `Equiv.Set.prod`.
-- total

--| def Finset.diag.{u_1} {α : Type u_1} (s : Finset α) : Finset (α × α)
--|   Given a finite set `s`, the diagonal, `s.diag` is the set of pairs of the form `(a, a)` for `a
--|   ∈ s`.
-- total

--| def Finset.offDiag.{u_1} {α : Type u_1} (s : Finset α) : Finset (α × α)
--|   Given a finite set `s`, the off-diagonal, `s.offDiag` is the set of pairs `(a, b)` with `a ≠
--|   b` for `a, b ∈ s`.
-- total

/-! ## Tags of operations not declared in this module -/
