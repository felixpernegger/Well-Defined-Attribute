module

public import Mathlib.Topology.Defs.Filter
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Order.Filter.Defs

/-!
# Well-definedness tags for `Mathlib.Topology.Defs.Filter`

The tags that can first be stated in `Mathlib.Topology.Defs.Filter` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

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

/-! ## Tags of operations not declared in this module -/
