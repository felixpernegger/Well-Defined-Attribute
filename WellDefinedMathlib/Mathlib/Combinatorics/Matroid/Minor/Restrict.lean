module

public import Mathlib.Combinatorics.Matroid.Minor.Restrict
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Set.Card

/-!
# Well-definedness tags for `Mathlib.Combinatorics.Matroid.Minor.Restrict`

The tags that can first be stated in `Mathlib.Combinatorics.Matroid.Minor.Restrict` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Matroid.restrictIndepMatroid.{u_1} {α : Type u_1} (M : Matroid α) (R : Set α) :
--|    IndepMatroid α
--|   The `IndepMatroid` whose independent sets are the independent subsets of `R`.
-- Questionable: as `Matroid.restrict` (built from it): the value for
-- `R ⊄ M.E` (extra loops) is described, but the honest restriction needs `R ⊆ M.E`.
declare_well_defined {α : Type*} (M : Matroid α) (R : Set α) :
    M.restrictIndepMatroid R if R ⊆ M.E

--| def Matroid.restrict.{u_1} {α : Type u_1} (M : Matroid α) (R : Set α) : Matroid α
--|   Change the ground set of a matroid to some `R : Set α`. The independent sets of the
--|   restriction are the independent subsets of the new ground set. Most commonly used when `R ⊆
--|   M.E`, but it is convenient not to require this. The elements of `R \ M.E` become 'loops'.
-- Questionable: the docstring documents the value for `R ⊄ M.E` instead of calling it junk; tagged
-- because the honest restriction only makes sense for `R ⊆ M.E` (`M ↾ R ≤r M` needs it).
declare_well_defined {α : Type*} (M : Matroid α) (R : Set α) : M.restrict R if R ⊆ M.E

/-! ## Tags of operations not declared in this module -/
