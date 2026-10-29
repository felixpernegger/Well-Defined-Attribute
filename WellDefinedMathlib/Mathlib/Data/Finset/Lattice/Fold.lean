module

public import Mathlib.Data.Finset.Lattice.Fold
import all Mathlib.Data.Finset.Lattice.Fold
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Hom.Defs
public import WellDefinedMathlib.Mathlib.Data.Finset.Card
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Order.SetNotation
public import WellDefinedMathlib.Mathlib.Order.TypeTags

/-!
# Well-definedness tags for `Mathlib.Data.Finset.Lattice.Fold`

Mirror of `Mathlib.Data.Finset.Lattice.Fold` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Data.Finset.Lattice.Fold`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.sup.{u_2, u_3} {α : Type u_2} {β : Type u_3} [SemilatticeSup α] [OrderBot α]
--|    (s : Finset β) (f : β → α) : α
--|   Supremum of a finite set: `sup {a, b, c} f = f a ⊔ f b ⊔ f c`
-- `sup ∅ f = ⊥` is the supremum of no elements.
-- total

--| def Finset.inf.{u_2, u_3} {α : Type u_2} {β : Type u_3} [SemilatticeInf α] [OrderTop α]
--|    (s : Finset β) (f : β → α) : α
--|   Infimum of a finite set: `inf {a, b, c} f = f a ⊓ f b ⊓ f c`
-- `inf ∅ f = ⊤` is the infimum of no elements.
-- total

--| def Finset.sup'.{u_2, u_3} {α : Type u_2} {β : Type u_3} [SemilatticeSup α] (s : Finset β)
--|    (H : s.Nonempty) (f : β → α) : α
--|   Given nonempty finset `s` then `s.sup' H f` is the supremum of its image under `f` in
--|   (possibly unbounded) join-semilattice `α`, where `H` is a proof of nonemptiness. If `α` has a
--|   bottom element you may instead use `Finset.sup` which does not require `s` nonempty.
-- total

--| def Finset.inf'.{u_2, u_3} {α : Type u_2} {β : Type u_3} [SemilatticeInf α] (s : Finset β)
--|    (H : s.Nonempty) (f : β → α) : α
--|   Given nonempty finset `s` then `s.inf' H f` is the infimum of its image under `f` in (possibly
--|   unbounded) meet-semilattice `α`, where `H` is a proof of nonemptiness. If `α` has a top
--|   element you may instead use `Finset.inf` which does not require `s` nonempty.
-- total

/-! ## Tags of operations not declared in this module -/
