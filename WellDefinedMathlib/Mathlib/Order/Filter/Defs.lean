module

public import Mathlib.Order.Filter.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Set.Operations
public import WellDefinedMathlib.Mathlib.Logic.Function.Iterate

/-!
# Well-definedness tags for `Mathlib.Order.Filter.Defs`

The tags that can first be stated in `Mathlib.Order.Filter.Defs` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Filter.Eventually.{u_1} {α : Type u_1} (p : α → Prop) (f : Filter α) : Prop
--|   `f.Eventually p` or `∀ᶠ x in f, p x` mean that `{x | p x} ∈ f`. E.g., `∀ᶠ x in atTop, p x`
--|   means that `p` holds true for sufficiently large `x`.
-- Only depends on `p` eventually along `f` (`Filter.eventually_congr`): junk values outside a set
-- of `f` (e.g. at finitely many `n` for `atTop`) cannot change the truth value.
-- trusted: delegation, the body needs `DefinedAt (p x)` for all `x`, the tag gives it eventually
declare_well_defined trusted {α : Type*} (p : α → Prop) (f : Filter α) :
  Filter.Eventually p f if [∀ᶠ x in f, DefinedAt (p x)]

--| def Filter.Frequently.{u_1} {α : Type u_1} (p : α → Prop) (f : Filter α) : Prop
--|   `f.Frequently p` or `∃ᶠ x in f, p x` mean that `{x | ¬p x} ∉ f`. E.g., `∃ᶠ x in atTop, p x`
--|   means that there exist arbitrarily large `x` for which `p` holds true.
-- Only depends on `p` eventually along `f` (`Filter.frequently_congr`).
declare_well_defined {α : Type*} (p : α → Prop) (f : Filter α) :
  Filter.Frequently p f if [∀ᶠ x in f, DefinedAt (p x)] by
  -- The delegation holds where `p` is defined everywhere.
  · exact Filter.univ_mem

--| def Filter.EventuallyEq.{u_1, u_2} {α : Type u_1} {β : Type u_2} (l : Filter α)
--|    (f g : α → β) : Prop
--|   Two functions `f` and `g` are *eventually equal* along a filter `l` if the set of `x` such
--|   that `f x = g x` belongs to `l`.
-- Only depends on `f` and `g` eventually along `l`.
declare_well_defined {α β : Type*} (l : Filter α) (f g : α → β) :
  Filter.EventuallyEq l f g if [∀ᶠ x in l, DefinedAt (f x), ∀ᶠ x in l, DefinedAt (g x)] by
  -- First the delegations, which hold where `f` and `g` are defined everywhere.
  all_goals first
    | exact Filter.univ_mem
    | exact l.inter_sets h_wd_1 h_wd_2

--| def Filter.EventuallyLE.{u_1, u_2} {α : Type u_1} {β : Type u_2} [LE β] (l : Filter α)
--|    (f g : α → β) : Prop
--|   A function `f` is eventually less than or equal to a function `g` at a filter `l`.
-- Only depends on `f` and `g` eventually along `l`.
declare_well_defined {α β : Type*} [LE β] (l : Filter α) (f g : α → β) :
  Filter.EventuallyLE l f g if [∀ᶠ x in l, DefinedAt (f x), ∀ᶠ x in l, DefinedAt (g x)] by
  -- First the delegations, which hold where `f` and `g` are defined everywhere.
  all_goals first
    | exact Filter.univ_mem
    | exact l.inter_sets h_wd_1 h_wd_2

--| def Filter.Tendsto.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α → β) (l₁ : Filter α)
--|    (l₂ : Filter β) : Prop
--|   `Filter.Tendsto` is the generic "limit of a function" predicate. `Tendsto f l₁ l₂` asserts
--|   that for every `l₂` neighborhood `a`, the `f`-preimage of `a` is an `l₁` neighborhood.
-- Only depends on `f` eventually along `l₁` (`Filter.tendsto_congr'`): junk values outside a set
-- of `l₁` (e.g. at finitely many `n` for `atTop`) cannot change the truth value.
-- trusted: delegation, the body needs `DefinedAt (f x)` for all `x`, the tag gives it eventually
declare_well_defined trusted {α β : Type*} (f : α → β) (l₁ : Filter α) (l₂ : Filter β) :
  Filter.Tendsto f l₁ l₂ if [∀ᶠ x in l₁, DefinedAt (f x)]

--| def Filter.IsBoundedUnder.{u_1, u_2} {α : Type u_1} {β : Type u_2} (r : α → α → Prop)
--|    (f : Filter β) (u : β → α) : Prop
--|   `f.IsBoundedUnder (≺) u`: the image of the filter `f` under `u` is eventually bounded w.r.t.
--|   the relation `≺`, i.e. eventually, it is bounded by some uniform bound.
-- Only depends on `u` eventually along `f` (it is a property of `map u f`).
-- trusted: delegation, the body needs `DefinedAt (u x)` for all `x`, the tag gives it eventually
declare_well_defined trusted {α β : Type*} (r : α → α → Prop) (f : Filter β)
    (u : β → α) :
  f.IsBoundedUnder r u if [∀ᶠ x in f, DefinedAt (u x)]

--| def Filter.IsCoboundedUnder.{u_1, u_2} {α : Type u_1} {β : Type u_2} (r : α → α → Prop)
--|    (f : Filter β) (u : β → α) : Prop
--|   `IsCoboundedUnder (≺) f u` states that the image of the filter `f` under the map `u` does not
--|   tend to infinity w.r.t. `≺`. This is also called frequently bounded. Will be usually
--|   instantiated with `≤` or `≥`.
-- Only depends on `u` eventually along `f` (it is a property of `map u f`).
-- trusted: delegation, the body needs `DefinedAt (u x)` for all `x`, the tag gives it eventually
declare_well_defined trusted {α β : Type*} (r : α → α → Prop) (f : Filter β)
    (u : β → α) :
  f.IsCoboundedUnder r u if [∀ᶠ x in f, DefinedAt (u x)]

/-! ## Tags of operations not declared in this module -/
