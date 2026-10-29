module

public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import all Mathlib.Topology.OpenPartialHomeomorph.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic
public import WellDefinedMathlib.Mathlib.Order.Filter.Cofinite
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Topology.OpenPartialHomeomorph.Defs`

Mirror of `Mathlib.Topology.OpenPartialHomeomorph.Defs` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Topology.OpenPartialHomeomorph.Defs`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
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

--| instance OpenPartialHomeomorph.instCoeFunForall.{u_1, u_3} {X : Type u_1} {Y : Type u_3}
--|    [TopologicalSpace X] [TopologicalSpace Y] :
--|    CoeFun (OpenPartialHomeomorph X Y) fun x ↦ X → Y

--| def OpenPartialHomeomorph.symm.{u_1, u_3} {X : Type u_1} {Y : Type u_3}
--|    [TopologicalSpace X] [TopologicalSpace Y] (e : OpenPartialHomeomorph X Y) :
--|    OpenPartialHomeomorph Y X
--|   The inverse of an open partial homeomorphism
-- The inverse as a bundled partial homeomorphism (its coercion is tagged).
-- total

--| def OpenPartialHomeomorph.Simps.apply.{u_1, u_3} {X : Type u_1} {Y : Type u_3}
--|    [TopologicalSpace X] [TopologicalSpace Y] (e : OpenPartialHomeomorph X Y) : X → Y
--|   See Note [custom simps projection]. We need to specify this projection explicitly in this
--|   case, because it is a composition of multiple projections.
-- skip: custom simps projection

--| def OpenPartialHomeomorph.Simps.symm_apply.{u_1, u_3} {X : Type u_1} {Y : Type u_3}
--|    [TopologicalSpace X] [TopologicalSpace Y] (e : OpenPartialHomeomorph X Y) : Y → X
--|   See Note [custom simps projection]
-- skip: custom simps projection

--| def Homeomorph.toOpenPartialHomeomorphOfImageEq.{u_1, u_3} {X : Type u_1} {Y : Type u_3}
--|    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (s : Set X) (hs : IsOpen s)
--|    (t : Set Y) (h : ⇑e '' s = t) : OpenPartialHomeomorph X Y
--|   Interpret a `Homeomorph` as an `OpenPartialHomeomorph` by restricting it to an open set `s` in
--|   the domain and to `t` in the codomain.
-- total

--| def Homeomorph.toOpenPartialHomeomorph.{u_1, u_3} {X : Type u_1} {Y : Type u_3}
--|    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) : OpenPartialHomeomorph X Y
--|   A homeomorphism induces an open partial homeomorphism on the whole space
-- total

--| def OpenPartialHomeomorph.replacePartialEquiv.{u_1, u_3} {X : Type u_1} {Y : Type u_3}
--|    [TopologicalSpace X] [TopologicalSpace Y] (e : OpenPartialHomeomorph X Y)
--|    (e' : PartialEquiv X Y) (h : e.toPartialEquiv = e') : OpenPartialHomeomorph X Y
--|   Replace `toPartialEquiv` field to provide better definitional equalities.
-- total

--| def OpenPartialHomeomorph.replaceEquiv.{u_1, u_3} {X : Type u_1} {Y : Type u_3}
--|    [TopologicalSpace X] [TopologicalSpace Y] (e : OpenPartialHomeomorph X Y)
--|    (e' : PartialEquiv X Y) (h : e.toPartialEquiv = e') : OpenPartialHomeomorph X Y
--|   **Alias** of `OpenPartialHomeomorph.replacePartialEquiv`.
--|
--|   ---
--|
--|   Replace `toPartialEquiv` field to provide better definitional equalities.
-- total

/-! ## Tags of operations not declared in this module -/
