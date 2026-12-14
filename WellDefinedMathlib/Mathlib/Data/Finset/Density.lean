module

public import Mathlib.Data.Finset.Density
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.Data.Finset.Image
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Finset.Density`

The tags that can first be stated in `Mathlib.Data.Finset.Density` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Finset.dens.{u_2} {α : Type u_2} [Fintype α] (s : Finset α) : ℚ≥0
--|   Density of a finset.
--|
--|   `dens s` is the number of elements of `s` divided by the size of the ambient type `α`.
-- Questionable: undocumented: for empty `α` it is `0 / 0 = 0` (the density of `∅` in an
-- empty type), where there is no meaningful proportion; `dens_univ` needs `Nonempty α`.
declare_well_defined {α : Type*} [Fintype α] (s : Finset α) : Finset.dens s if Nonempty α

/-! ## Tags of operations not declared in this module -/
