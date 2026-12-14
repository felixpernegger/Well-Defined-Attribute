module

public import Mathlib.LinearAlgebra.LinearPMap
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.LinearPMap`

The tags that can first be stated in `Mathlib.LinearAlgebra.LinearPMap` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Submodule.toLinearPMap.{u_1, u_4, u_5} {R : Type u_1} [Ring R] {E : Type u_4}
--|    [AddCommGroup E] [Module R E] {F : Type u_5} [AddCommGroup F] [Module R F]
--|    (g : Submodule R (E × F)) : E →ₗ.[R] F
--|   Define a `LinearPMap` from its graph.
--|
--|   In the case that the submodule is not a graph of a `LinearPMap` then the underlying linear map
--|   is just the zero map.
-- Questionable: the docstring documents the zero map when `g` is not the graph of a
-- `LinearPMap`; that zero map does not have `g` as its graph.
declare_well_defined {R : Type*} [Ring R] {E : Type*} [AddCommGroup E] [Module R E] {F : Type*}
    [AddCommGroup F] [Module R F] (g : Submodule R (E × F)) :
  Submodule.toLinearPMap g if ∀ x : E × F, x ∈ g → x.fst = 0 → x.snd = 0

--| def LinearPMap.inverse.{u_1, u_4, u_5} {R : Type u_1} [Ring R] {E : Type u_4}
--|    [AddCommGroup E] [Module R E] {F : Type u_5} [AddCommGroup F] [Module R F]
--|    (f : E →ₗ.[R] F) : F →ₗ.[R] E
--|   The inverse of a `LinearPMap`.
-- Undocumented junk: the inverse is `toLinearPMap` of the swapped graph, which is a graph
-- only if `f` is injective; otherwise the map on `f.toFun.range` is `0`.
declare_well_defined {R : Type*} [Ring R] {E : Type*} [AddCommGroup E] [Module R E]
    {F : Type*}
    [AddCommGroup F] [Module R F] (f : E →ₗ.[R] F) :
  LinearPMap.inverse f if f.ker = ⊥ by
  · rintro _ ⟨p, hp, rfl⟩ h0
    obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff f).1 hp
    have h1 : f y = 0 := by rw [hy2]; simpa using h0
    have hmem : (y : E) ∈ f.ker := by simpa [LinearPMap.ker] using h1
    rw [h_wd] at hmem
    simpa [← hy1] using hmem

/-! ## Tags of operations not declared in this module -/
