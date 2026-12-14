module

public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Image
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Topology.OpenPartialHomeomorph.Defs`

The tags that can first be stated in `Mathlib.Topology.OpenPartialHomeomorph.Defs` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def OpenPartialHomeomorph.toFun'.{u_1, u_3} {X : Type u_1} {Y : Type u_3}
--|    [TopologicalSpace X] [TopologicalSpace Y] (e : OpenPartialHomeomorph X Y) : X → Y
--|   Coercion of an open partial homeomorphisms to a function. We don't use `e.toFun` because it is
--|   actually `e.toPartialEquiv.toFun`, so `simp` will apply lemmas about `toPartialEquiv`.
-- Tags the coercion `⇑e` (`@[coe] toFun'`): the values outside `e.source` are arbitrary
-- (e.g. `UpperHalfPlane.ofComplex_apply_of_im_nonpos`), as for `Bundle.Trivialization.toFun'`.
declare_well_defined {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (x : X) :
  OpenPartialHomeomorph.toFun' e x if x ∈ e.source

/-! ## Tags of operations not declared in this module -/
