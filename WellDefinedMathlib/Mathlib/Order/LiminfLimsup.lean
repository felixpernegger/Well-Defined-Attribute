module

public import Mathlib.Order.LiminfLimsup
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic
public import WellDefinedMathlib.Mathlib.Order.Filter.Defs

/-!
# Well-definedness tags for `Mathlib.Order.LiminfLimsup`

The tags that can first be stated in `Mathlib.Order.LiminfLimsup` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Filter.limsSup.{u_1} {α : Type u_1} [ConditionallyCompleteLattice α] (f : Filter α) :
--|    α
--|   The `limsSup` of a filter `f` is the infimum of the `a` such that the inequality `x ≤ a`
--|   eventually holds for `f`.
-- As `limsup`: junk for unbounded filters (always fine in complete lattices).
declare_well_defined {α : Type*} [ConditionallyCompleteLattice α] (f : Filter α) :
  f.limsSup if [f.IsBounded (· ≤ ·), f.IsCobounded (· ≤ ·)]

--| def Filter.limsInf.{u_1} {α : Type u_1} [ConditionallyCompleteLattice α] (f : Filter α) :
--|    α
--|   The `limsInf` of a filter `f` is the supremum of the `a` such that the inequality `x ≥ a`
--|   eventually holds for `f`.
declare_well_defined {α : Type*} [ConditionallyCompleteLattice α] (f : Filter α) :
  f.limsInf if [f.IsBounded (· ≥ ·), f.IsCobounded (· ≥ ·)]

--| def Filter.limsup.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [ConditionallyCompleteLattice α] (u : β → α) (f : Filter β) : α
--|   The `limsup` of a function `u` along a filter `f` is the infimum of the `a` such that the
--|   inequality `u x ≤ a` eventually holds for `f`.
-- `limsup` and `liminf` are junk for unbounded functions (always fine in complete lattices); they
-- only depend on `u` eventually along `f` (`Filter.limsup_congr`).
-- trusted: delegation, the body needs `DefinedAt (u x)` for all `x`, the tag gives it eventually
declare_well_defined trusted {α β : Type*} [ConditionallyCompleteLattice α] (u : β → α)
    (f : Filter β) :
  Filter.limsup u f if [∀ᶠ x in f, DefinedAt (u x), f.IsBoundedUnder (· ≤ ·) u,
    f.IsCoboundedUnder (· ≤ ·) u]

--| def Filter.liminf.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [ConditionallyCompleteLattice α] (u : β → α) (f : Filter β) : α
--|   The `liminf` of a function `u` along a filter `f` is the supremum of the `a` such that the
--|   inequality `u x ≥ a` eventually holds for `f`.
-- trusted: delegation, the body needs `DefinedAt (u x)` for all `x`, the tag gives it eventually
declare_well_defined trusted {α β : Type*} [ConditionallyCompleteLattice α] (u : β → α)
    (f : Filter β) :
  Filter.liminf u f if [∀ᶠ x in f, DefinedAt (u x), f.IsBoundedUnder (· ≥ ·) u,
    f.IsCoboundedUnder (· ≥ ·) u]

--| def Filter.blimsup.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [ConditionallyCompleteLattice α] (u : β → α) (f : Filter β) (p : β → Prop) : α
--|   The `blimsup` of a function `u` along a filter `f`, bounded by a predicate `p`, is the infimum
--|   of the `a` such that the inequality `u x ≤ a` eventually holds for `f`, whenever `p x` holds.
-- `blimsup u f p = limsup u (f ⊓ 𝓟 {x | p x})`.
declare_well_defined {α β : Type*} [ConditionallyCompleteLattice α] (u : β → α)
    (f : Filter β)
    (p : β → Prop) :
  Filter.blimsup u f p if [∀ᶠ x in f ⊓ Filter.principal {x | p x}, DefinedAt (u x),
    (f ⊓ Filter.principal {x | p x}).IsBoundedUnder (· ≤ ·) u,
    (f ⊓ Filter.principal {x | p x}).IsCoboundedUnder (· ≤ ·) u] by
  -- The delegation holds where `u` is defined everywhere.
  · exact Filter.univ_mem
  · exact Filter.eventually_inf_principal.1 h_wd_1

--| def Filter.bliminf.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [ConditionallyCompleteLattice α] (u : β → α) (f : Filter β) (p : β → Prop) : α
--|   The `bliminf` of a function `u` along a filter `f`, bounded by a predicate `p`, is the
--|   supremum of the `a` such that the inequality `a ≤ u x` eventually holds for `f` whenever `p x`
--|   holds.
declare_well_defined {α β : Type*} [ConditionallyCompleteLattice α] (u : β → α)
    (f : Filter β)
    (p : β → Prop) :
  Filter.bliminf u f p if [∀ᶠ x in f ⊓ Filter.principal {x | p x}, DefinedAt (u x),
    (f ⊓ Filter.principal {x | p x}).IsBoundedUnder (· ≥ ·) u,
    (f ⊓ Filter.principal {x | p x}).IsCoboundedUnder (· ≥ ·) u] by
  -- The delegation holds where `u` is defined everywhere.
  · exact Filter.univ_mem
  · exact Filter.eventually_inf_principal.1 h_wd_1

/-! ## Tags of operations not declared in this module -/
