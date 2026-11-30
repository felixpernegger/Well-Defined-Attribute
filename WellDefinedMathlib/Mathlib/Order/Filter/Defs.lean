module

public import Mathlib.Order.Filter.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Logic.Equiv.Defs
public import WellDefinedMathlib.Mathlib.Logic.Function.Iterate
public import WellDefinedMathlib.Mathlib.Order.SetNotation

/-!
# Well-definedness tags for `Mathlib.Order.Filter.Defs`

Mirror of `Mathlib.Order.Filter.Defs` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Order.Filter.Defs`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance Filter.instMembership.{u_1} {α : Type u_1} : Membership (Set α) (Filter α)

--| def Filter.copy.{u_1} {α : Type u_1} (f : Filter α) (S : Set (Set α))
--|    (hmem : ∀ (s : Set α), s ∈ S ↔ s ∈ f) : Filter α
--|   Override `sets` field of a filter to provide better definitional equality.
-- total

--| def Filter.comk.{u_1} {α : Type u_1} (p : Set α → Prop) (he : p ∅)
--|    (hmono : ∀ (t : Set α), p t → ∀ s ⊆ t, p s)
--|    (hunion : ∀ (s : Set α), p s → ∀ (t : Set α), p t → p (s ∪ t)) : Filter α
--|   Construct a filter from a property that is stable under finite unions. A set `s` belongs to
--|   `Filter.comk p _ _ _` iff its complement satisfies the predicate `p`. This constructor is
--|   useful to define filters like `Filter.cofinite`.
-- total

--| def Filter.principal.{u_1} {α : Type u_1} (s : Set α) : Filter α
--|   The principal filter of `s` is the collection of all supersets of `s`.
-- total

--| instance Filter.instPure.{u_3} : Pure Filter

--| def Filter.ker.{u_1} {α : Type u_1} (f : Filter α) : Set α
--|   The *kernel* of a filter is the intersection of all its sets.
-- total

--| def Filter.join.{u_1} {α : Type u_1} (f : Filter (Filter α)) : Filter α
--|   The join of a filter of filters is defined by the relation `s ∈ join f ↔ {t | s ∈ t} ∈ f`.
-- total

--| instance Filter.instPartialOrder.{u_1} {α : Type u_1} : PartialOrder (Filter α)

--| instance Filter.instSupSet.{u_1} {α : Type u_1} : SupSet (Filter α)

--| def Filter.sInf.{u_1} {α : Type u_1} (s : Set (Filter α)) : Filter α
--|   Infimum of a set of filters. This definition is marked as irreducible so that Lean doesn't try
--|   to unfold it when unifying expressions.
-- total

--| instance Filter.instInfSet.{u_1} {α : Type u_1} : InfSet (Filter α)

--| instance Filter.instTop.{u_1} {α : Type u_1} : Top (Filter α)

--| instance Filter.instBot.{u_1} {α : Type u_1} : Bot (Filter α)

--| instance Filter.instInf.{u_1} {α : Type u_1} : Min (Filter α)

--| instance Filter.instSup.{u_1} {α : Type u_1} : Max (Filter α)

--| instance Filter.instSDiff.{u_1} {α : Type u_1} : SDiff (Filter α)

--| instance Filter.instHNot.{u_1} {α : Type u_1} : HNot (Filter α)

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

--| def Filter.EventuallyEqSet.{u_1} {α : Type u_1} (l : Filter α) (s t : Set α) : Prop
--|   Two sets `s` and `t` are *eventually equal* along a filter `l` if the set of `x` such that `x
--|   ∈ s ↔ x ∈ t` belongs to `l`.
--|
--|   This is definitionally `(· ∈ s) =ᶠ[l] (· ∈ t)`, but it is a separate definition (rather than
--|   an abbreviation) to avoid simp unfolding membership of concrete sets.
-- total

--| def Filter.EventuallySubset.{u_1} {α : Type u_1} (l : Filter α) (s t : Set α) : Prop
--|   A set `s` is *eventually contained* in a set `t` along a filter `l` if the set of `x` such
--|   that `x ∈ s → x ∈ t` belongs to `l`.
--|
--|   This is definitionally `(· ∈ s) ≤ᶠ[l] (· ∈ t)`, but it is a separate definition (rather than
--|   an abbreviation) to avoid simp unfolding membership of concrete sets.
-- total

--| def Filter.map.{u_1, u_2} {α : Type u_1} {β : Type u_2} (m : α → β) (f : Filter α) :
--|    Filter β
--|   The forward map of a filter
-- total

--| def Filter.Tendsto.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α → β) (l₁ : Filter α)
--|    (l₂ : Filter β) : Prop
--|   `Filter.Tendsto` is the generic "limit of a function" predicate. `Tendsto f l₁ l₂` asserts
--|   that for every `l₂` neighborhood `a`, the `f`-preimage of `a` is an `l₁` neighborhood.
-- Only depends on `f` eventually along `l₁` (`Filter.tendsto_congr'`): junk values outside a set
-- of `l₁` (e.g. at finitely many `n` for `atTop`) cannot change the truth value.
-- trusted: delegation, the body needs `DefinedAt (f x)` for all `x`, the tag gives it eventually
declare_well_defined trusted {α β : Type*} (f : α → β) (l₁ : Filter α) (l₂ : Filter β) :
  Filter.Tendsto f l₁ l₂ if [∀ᶠ x in l₁, DefinedAt (f x)]

--| def Filter.comap.{u_1, u_2} {α : Type u_1} {β : Type u_2} (m : α → β) (f : Filter β) :
--|    Filter α
--|   The inverse map of a filter. A set `s` belongs to `Filter.comap m f` if either of the
--|   following equivalent conditions hold.
--|
--|   1. There exists a set `t ∈ f` such that `m ⁻¹' t ⊆ s`. This is used as a definition.
--|   2. The set `kernImage m s = {y | ∀ x, m x = y → x ∈ s}` belongs to `f`, see
--|   `Filter.mem_comap'`.
--|   3. The set `(m '' sᶜ)ᶜ` belongs to `f`, see `Filter.mem_comap_iff_compl` and
--|   `Filter.compl_mem_comap`.
-- `comap` along a constant map is honest (`comap_const_of_notMem` computes it).
-- total

--| def Filter.coprod.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : Filter α) (g : Filter β) :
--|    Filter (α × β)
--|   Coproduct of filters.
-- total

--| instance Filter.instSProd.{u_1, u_2} {α : Type u_1} {β : Type u_2} :
--|    SProd (Filter α) (Filter β) (Filter (α × β))

--| def Filter.pi.{u_3, u_4} {ι : Type u_3} {α : ι → Type u_4} (f : (i : ι) → Filter (α i)) :
--|    Filter ((i : ι) → α i)
--|   The product of an indexed family of filters.
-- total

--| def Filter.bind.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : Filter α)
--|    (m : α → Filter β) : Filter β
--|   The monadic bind operation on filter is defined the usual way in terms of `map` and `join`.
--|
--|   Unfortunately, this `bind` does not result in the expected applicative. See `Filter.seq` for
--|   the applicative instance.
-- total

--| def Filter.seq.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : Filter (α → β))
--|    (g : Filter α) : Filter β
--|   The applicative sequentiation operation. This is not induced by the bind operation.
-- total

--| def Filter.curry.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : Filter α) (g : Filter β) :
--|    Filter (α × β)
--|   This filter is characterized by `Filter.eventually_curry_iff`: `(∀ᶠ (x : α × β) in f.curry g,
--|   p x) ↔ ∀ᶠ (x : α) in f, ∀ᶠ (y : β) in g, p (x, y)`. Useful in adding quantifiers to the middle
--|   of `Tendsto`s. See `hasFDerivAt_of_tendstoUniformlyOnFilter`.
-- total

--| instance Filter.instBind.{u_3} : Bind Filter

--| instance Filter.instFunctor.{u_3} : Functor Filter

--| def Filter.lift.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : Filter α)
--|    (g : Set α → Filter β) : Filter β
--|   A variant on `bind` using a function `g` taking a set instead of a member of `α`. This is
--|   essentially a push-forward along a function mapping each set to a filter.
-- total

--| def Filter.lift'.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : Filter α)
--|    (h : Set α → Set β) : Filter β
--|   Specialize `lift` to functions `Set α → Set β`. This can be viewed as a generalization of
--|   `map`. This is essentially a push-forward along a function mapping each set to a set.
-- total

--| def Filter.IsBounded.{u_1} {α : Type u_1} (r : α → α → Prop) (f : Filter α) : Prop
--|   `f.IsBounded r`: the filter `f` is eventually bounded w.r.t. the relation `r`, i.e.
--|   eventually, it is bounded by some uniform bound. `r` will be usually instantiated with `(· ≤
--|   ·)` or `(· ≥ ·)`.
-- total

--| def Filter.IsBoundedUnder.{u_1, u_2} {α : Type u_1} {β : Type u_2} (r : α → α → Prop)
--|    (f : Filter β) (u : β → α) : Prop
--|   `f.IsBoundedUnder (≺) u`: the image of the filter `f` under `u` is eventually bounded w.r.t.
--|   the relation `≺`, i.e. eventually, it is bounded by some uniform bound.
-- Only depends on `u` eventually along `f` (it is a property of `map u f`).
-- trusted: delegation, the body needs `DefinedAt (u x)` for all `x`, the tag gives it eventually
declare_well_defined trusted {α β : Type*} (r : α → α → Prop) (f : Filter β)
    (u : β → α) :
  f.IsBoundedUnder r u if [∀ᶠ x in f, DefinedAt (u x)]

--| def Filter.IsCobounded.{u_1} {α : Type u_1} (r : α → α → Prop) (f : Filter α) : Prop
--|   `IsCobounded (≺) f` states that the filter `f` does not tend to infinity w.r.t. `≺`. This is
--|   also called frequently bounded. Will be usually instantiated with `≤` or `≥`.
--|
--|   There is a subtlety in this definition: we want `f.IsCobounded` to hold for any `f` in the
--|   case of complete lattices. This will be relevant to deduce theorems on complete lattices from
--|   their versions on conditionally complete lattices with additional assumptions. We have to be
--|   careful in the edge case of the trivial filter containing the empty set: the other natural
--|   definition `¬ ∀ a, ∀ᶠ n in f, a ≤ n` would not work as well in this case.
-- total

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
