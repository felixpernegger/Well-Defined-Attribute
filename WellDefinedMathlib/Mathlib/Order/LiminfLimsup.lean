module

public import Mathlib.Order.LiminfLimsup
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Order.Group.Unbundled.Abs
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic
public import WellDefinedMathlib.Mathlib.Order.Filter.Cofinite

/-!
# Well-definedness tags for `Mathlib.Order.LiminfLimsup`

Mirror of `Mathlib.Order.LiminfLimsup` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Order.LiminfLimsup`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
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

--| def Filter.liminfReparam.{u_1, u_4, u_5} {α : Type u_1} {ι : Type u_4} {ι' : Type u_5}
--|    [ConditionallyCompleteLinearOrder α] (f : ι → α) (s : ι' → Set ι) (p : ι' → Prop)
--|    [Countable (Subtype p)] [Nonempty (Subtype p)] (j : Subtype p) : Subtype p
--|   Given an indexed family of sets `s j` over `j : Subtype p` and a function `f`, then
--|   `liminfReparam j` is equal to `j` if `f` is bounded below on `s j`, and otherwise to some
--|   index `k` such that `f` is bounded below on `s k` (if there exists one). To ensure good
--|   measurability behavior, this index `k` is chosen as the minimal suitable index. This function
--|   is used to write down a liminf in a measurable way, in `Filter.HasBasis.liminf_eq_ciSup_ciInf`
--|   and `Filter.HasBasis.liminf_eq_ite`.
-- skip: auxiliary reindexing for `liminf_eq_iSup_iInf`-style lemmas

--| def Filter.limsupReparam.{u_1, u_4, u_5} {α : Type u_1} {ι : Type u_4} {ι' : Type u_5}
--|    [ConditionallyCompleteLinearOrder α] (f : ι → α) (s : ι' → Set ι) (p : ι' → Prop)
--|    [Countable (Subtype p)] [Nonempty (Subtype p)] (j : Subtype p) : Subtype p
--|   Given an indexed family of sets `s j` and a function `f`, then `limsupReparam j` is equal to
--|   `j` if `f` is bounded above on `s j`, and otherwise to some index `k` such that `f` is bounded
--|   above on `s k` (if there exists one). To ensure good measurability behavior, this index `k` is
--|   chosen as the minimal suitable index. This function is used to write down a limsup in a
--|   measurable way, in `Filter.HasBasis.limsup_eq_ciInf_ciSup` and
--|   `Filter.HasBasis.limsup_eq_ite`.
-- skip: auxiliary reindexing for `limsup_eq_iInf_iSup`-style lemmas

--| def Filter.liminf_reparam.{u_1, u_4, u_5} {α : Type u_1} {ι : Type u_4} {ι' : Type u_5}
--|    [ConditionallyCompleteLinearOrder α] (f : ι → α) (s : ι' → Set ι) (p : ι' → Prop)
--|    [Countable (Subtype p)] [Nonempty (Subtype p)] (j : Subtype p) : Subtype p
--|   **Alias** of `Filter.liminfReparam`.
--|
--|   ---
--|
--|   Given an indexed family of sets `s j` over `j : Subtype p` and a function `f`, then
--|   `liminfReparam j` is equal to `j` if `f` is bounded below on `s j`, and otherwise to some
--|   index `k` such that `f` is bounded below on `s k` (if there exists one). To ensure good
--|   …
-- skip: deprecated alias of `liminfReparam`

--| def Filter.limsup_reparam.{u_1, u_4, u_5} {α : Type u_1} {ι : Type u_4} {ι' : Type u_5}
--|    [ConditionallyCompleteLinearOrder α] (f : ι → α) (s : ι' → Set ι) (p : ι' → Prop)
--|    [Countable (Subtype p)] [Nonempty (Subtype p)] (j : Subtype p) : Subtype p
--|   **Alias** of `Filter.limsupReparam`.
--|
--|   ---
--|
--|   Given an indexed family of sets `s j` and a function `f`, then `limsupReparam j` is equal to
--|   `j` if `f` is bounded above on `s j`, and otherwise to some index `k` such that `f` is bounded
--|   above on `s k` (if there exists one). To ensure good measurability behavior, this index `k` is
--|   …
-- skip: deprecated alias of `limsupReparam`

/-! ## Tags of operations not declared in this module -/
