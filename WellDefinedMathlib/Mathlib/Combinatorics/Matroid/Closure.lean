module

public import Mathlib.Combinatorics.Matroid.Closure
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.Matroid.Minor.Restrict

/-!
# Well-definedness tags for `Mathlib.Combinatorics.Matroid.Closure`

The tags that can first be stated in `Mathlib.Combinatorics.Matroid.Closure` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Matroid.closure.{u_2} {α : Type u_2} (M : Matroid α) (X : Set α) : Set α
--|   The closure of `X ⊆ M.E` is the intersection of all the flats of `M` containing `X`. A set `X`
--|   that doesn't satisfy `X ⊆ M.E` has the junk value `M.closure X := M.closure (X ∩ M.E)`.
declare_well_defined {α : Type*} (M : Matroid α) (X : Set α) : M.closure X if X ⊆ M.E

/-! ## Tags of operations not declared in this module -/
