module

public import Mathlib.Topology.Defs.Filter
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Logic.Embedding.Basic
public import WellDefinedMathlib.Mathlib.Order.Filter.Defs
public import WellDefinedMathlib.Mathlib.Order.SymmDiff
public import WellDefinedMathlib.Mathlib.Order.TypeTags

/-!
# Well-definedness tags for `Mathlib.Topology.Defs.Filter`

Mirror of `Mathlib.Topology.Defs.Filter` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Topology.Defs.Filter`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def nhds.{u_3} {X : Type u_3} [TopologicalSpace X] (x : X) : Filter X
--|   A set is called a neighborhood of `x` if it contains an open set around `x`. The set of all
--|   neighborhoods of `x` forms a filter, the neighborhood filter at `x`, is here defined as the
--|   infimum over the principal filters of all open sets containing `x`.
-- total

--| def nhdsWithin.{u_1} {X : Type u_1} [TopologicalSpace X] (x : X) (s : Set X) : Filter X
--|   The "neighborhood within" filter. Elements of `𝓝[s] x` are sets containing the intersection of
--|   `s` and a neighborhood of `x`.
-- total

--| def nhdsSet.{u_1} {X : Type u_1} [TopologicalSpace X] (s : Set X) : Filter X
--|   The filter of neighborhoods of a set in a topological space.
-- total

--| def nhdsSetWithin.{u_1} {X : Type u_1} [TopologicalSpace X] (s t : Set X) : Filter X
--|   The "neighbourhood within" filter for sets. Elements of `𝓝[t] s` are sets containing the
--|   intersection of `t` and a neighbourhood of `s`.
-- total

--| def nhdsKer.{u_1} {X : Type u_1} [TopologicalSpace X] (s : Set X) : Set X
--|   The *neighborhoods kernel* of a set is the intersection of all its neighborhoods. In an
--|   Alexandrov-discrete space, this is the smallest neighborhood of the set.
-- total

--| def ContinuousAt.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [TopologicalSpace X]
--|    [TopologicalSpace Y] (f : X → Y) (x : X) : Prop
--|   A function between topological spaces is continuous at a point `x₀` if `f x` tends to `f x₀`
--|   when `x` tends to `x₀`.
-- total

--| def ContinuousWithinAt.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [TopologicalSpace X]
--|    [TopologicalSpace Y] (f : X → Y) (s : Set X) (x : X) : Prop
--|   A function between topological spaces is continuous at a point `x₀` within a subset `s` if `f
--|   x` tends to `f x₀` when `x` tends to `x₀` while staying within `s`.
-- total

--| def ContinuousOn.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [TopologicalSpace X]
--|    [TopologicalSpace Y] (f : X → Y) (s : Set X) : Prop
--|   A function between topological spaces is continuous on a subset `s` when it's continuous at
--|   every point of `s` within `s`.
-- total

--| def Specializes.{u_1} {X : Type u_1} [TopologicalSpace X] (x y : X) : Prop
--|   `x` specializes to `y` (notation: `x ⤳ y`) if either of the following equivalent properties
--|   hold:
--|
--|   * `𝓝 x ≤ 𝓝 y`; this property is used as the definition;
--|   * `pure x ≤ 𝓝 y`; in other words, any neighbourhood of `y` contains `x`;
--|   * `y ∈ closure {x}`;
--|   * `closure {y} ⊆ closure {x}`;
--|   …
-- total

--| def Inseparable.{u_1} {X : Type u_1} [TopologicalSpace X] (x y : X) : Prop
--|   Two points `x` and `y` in a topological space are `Inseparable`, or *topologically
--|   indistinguishable*, if any of the following equivalent properties hold:
--|
--|   - `𝓝 x = 𝓝 y`; we use this property as the definition;
--|   - for any open set `s`, `x ∈ s ↔ y ∈ s`, see `inseparable_iff_forall_isOpen`;
--|   - for any closed set `s`, `x ∈ s ↔ y ∈ s`, see `inseparable_iff_forall_isClosed`;
--|   - `x ∈ closure {y}` and `y ∈ closure {x}`, see `inseparable_iff_mem_closure`;
--|   - `closure {x} = closure {y}`, see `inseparable_iff_closure_eq`.
-- total

--| def specializationPreorder.{u_1} (X : Type u_1) [TopologicalSpace X] : Preorder X
--|   Specialization forms a preorder on the topological space.
-- total

--| def inseparableSetoid.{u_1} (X : Type u_1) [TopologicalSpace X] : Setoid X
--|   A `setoid` version of `Inseparable`, used to define the `SeparationQuotient`.
-- total

--| def SeparationQuotient.{u_1} (X : Type u_1) [TopologicalSpace X] : Type u_1
--|   The quotient of a topological space by its `inseparableSetoid`. Also called the Kolmogorov
--|   quotient. This quotient is guaranteed to be a T₀ space.
-- total

--| def IsLocallyClosedAt.{u_1} {X : Type u_1} [TopologicalSpace X] (s : Set X) (x : X) : Prop
--|   A set `s` is locally closed at a point `x` if there is a neighborhood `U` of `x` and a closed
--|   set `Z` such that `U ∩ s = U ∩ Z`. Also see `isLocallyClosedAt_tfae` and other lemmas in
--|   `Mathlib/Topology/LocallyClosed.lean`.
-- total

--| def Filter.lim.{u_1} {X : Type u_1} [TopologicalSpace X] [Nonempty X] (f : Filter X) : X
--|   If `f` is a filter, then `Filter.lim f` is a limit of the filter, if it exists.
-- `Classical.epsilon` if `f` has no limit; every point is a limit of `⊥`.
declare_well_defined {X : Type*} [TopologicalSpace X] [Nonempty X] (f : Filter X) :
  Filter.lim f if [f.NeBot, ∃ x, f ≤ nhds x]

--| def Filter.limUnder.{u_1, u_3} {X : Type u_1} [TopologicalSpace X] {α : Type u_3}
--|    [Nonempty X] (f : Filter α) (g : α → X) : X
--|   If `f` is a filter in `α` and `g : α → X` is a function, then `Filter.limUnder f g` is a limit
--|   of `g` at `f`, if it exists.
-- `Classical.epsilon` if `g` has no limit along `f`; every point is a limit along `⊥`.
-- trusted: delegation, the eventual `DefinedAt (g x)` condition does not show `DefinedAt (g a)` for
-- every `a`
declare_well_defined trusted {X : Type*} [TopologicalSpace X] {α : Type*} [Nonempty X]
    (f : Filter α)
    (g : α → X) :
  Filter.limUnder f g if [∀ᶠ x in f, DefinedAt (g x), f.NeBot, ∃ x, Filter.Tendsto g f (nhds x)]

--| def ClusterPt.{u_1} {X : Type u_1} [TopologicalSpace X] (x : X) (F : Filter X) : Prop
--|   A point `x` is a cluster point of a filter `F` if `𝓝 x ⊓ F ≠ ⊥`. Also known as an accumulation
--|   point or a limit point, but beware that terminology varies. This is *not* the same as asking
--|   `𝓝[≠] x ⊓ F ≠ ⊥`, which is called `AccPt` in Mathlib. See `mem_closure_iff_clusterPt` in
--|   particular.
-- total

--| def MapClusterPt.{u_1, u_3} {X : Type u_1} [TopologicalSpace X] {ι : Type u_3} (x : X)
--|    (F : Filter ι) (u : ι → X) : Prop
--|   A point `x` is a cluster point of a sequence `u` along a filter `F` if it is a cluster point
--|   of `map u F`.
-- total

--| def AccPt.{u_1} {X : Type u_1} [TopologicalSpace X] (x : X) (F : Filter X) : Prop
--|   A point `x` is an accumulation point of a filter `F` if `𝓝[≠] x ⊓ F ≠ ⊥`. See also
--|   `ClusterPt`.
-- total

--| def IsCompact.{u_1} {X : Type u_1} [TopologicalSpace X] (s : Set X) : Prop
--|   A set `s` is compact if for every nontrivial filter `f` that contains `s`, there exists `a ∈
--|   s` such that every set of `f` meets every neighborhood of `a`.
-- total

--| def Filter.cocompact.{u_1} (X : Type u_1) [TopologicalSpace X] : Filter X
--|   `Filter.cocompact` is the filter generated by complements to compact sets.
-- total

--| def Filter.coclosedCompact.{u_1} (X : Type u_1) [TopologicalSpace X] : Filter X
--|   `Filter.coclosedCompact` is the filter generated by complements to closed compact sets. In a
--|   Hausdorff space, this is the same as `Filter.cocompact`.
-- total

/-! ## Tags of operations not declared in this module -/
