module

public import Mathlib.Combinatorics.Matroid.Circuit
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.Matroid.Closure

/-!
# Well-definedness tags for `Mathlib.Combinatorics.Matroid.Circuit`

The tags that can first be stated in `Mathlib.Combinatorics.Matroid.Circuit` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Matroid.fundCircuit.{u_1} {α : Type u_1} (M : Matroid α) (e : α) (I : Set α) : Set α
--|   For an independent set `I` and some `e ∈ M.closure I \ I`, `M.fundCircuit e I` is the unique
--|   circuit contained in `insert e I`. For the fact that this is a circuit, see
--|   `Matroid.Indep.fundCircuit_isCircuit`, and the fact that it is unique, see
--|   `Matroid.IsCircuit.eq_fundCircuit_of_subset`. Has the junk value `{e}` if `e ∈ I` or `e ∉
--|   M.E`, and `insert e I` if `e ∈ M.E \ M.closure I`.
declare_well_defined {α : Type*} (M : Matroid α) (e : α) (I : Set α) :
    M.fundCircuit e I if [M.Indep I, e ∈ M.closure I, e ∉ I] by
  · exact h_wd_1.subset_ground
  · exact Set.singleton_subset_iff.2 (M.closure_subset_ground I h_wd_2)
  · exact h.trans h_wd_1.subset_ground

--| def Matroid.fundCocircuit.{u_1} {α : Type u_1} (M : Matroid α) (e : α) (B : Set α) : Set α
--|   The fundamental cocircuit for `B` and `e`: that is, the unique cocircuit `K` of `M` for which
--|   `K ∩ B = {e}`. Should be used when `B` is a base and `e ∈ B`. Has the junk value `{e}` if `e ∉
--|   B` or `e ∉ M.E`.
declare_well_defined {α : Type*} (M : Matroid α) (e : α) (B : Set α) :
    M.fundCocircuit e B if [M.IsBase B, e ∈ B] by
  · exact h_wd_1.compl_isBase_dual.indep
  · have hb := h_wd_1.compl_isBase_dual
    rw [Matroid.dual_ground, hb.closure_eq]
    exact h_wd_1.subset_ground h_wd_2

/-! ## Tags of operations not declared in this module -/
