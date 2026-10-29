module

public import Mathlib.Data.Finset.Preimage
import all Mathlib.Data.Finset.Preimage
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Lattice.Fold
public import WellDefinedMathlib.Mathlib.Data.Finset.Union
public import WellDefinedMathlib.Mathlib.Data.Fintype.Card

/-!
# Well-definedness tags for `Mathlib.Data.Finset.Preimage`

Mirror of `Mathlib.Data.Finset.Preimage` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Finset.Preimage`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.preimage.{u, v} {α : Type u} {β : Type v} (s : Finset β) (f : α → β)
--|    (hf : Set.InjOn f (f ⁻¹' ↑s)) : Finset α
--|   Preimage of `s : Finset β` under a map `f` injective on `f ⁻¹' s` as a `Finset`.
-- total

--| def Equiv.restrictPreimageFinset.{u, v} {α : Type u} {β : Type v} (e : α ≃ β)
--|    (s : Finset β) : ↥(s.preimage ⇑e ⋯) ≃ ↥s
--|   Given an equivalence `e : α ≃ β` and `s : Finset β`, restrict `e` to an equivalence from `e
--|   ⁻¹' s` to `s`.
-- total

/-! ## Tags of operations not declared in this module -/
