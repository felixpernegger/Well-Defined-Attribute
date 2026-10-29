module

public import Mathlib.Combinatorics.Matroid.Closure
import all Mathlib.Combinatorics.Matroid.Closure
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.Matroid.Minor.Restrict

/-!
# Well-definedness tags for `Mathlib.Combinatorics.Matroid.Closure`

Mirror of `Mathlib.Combinatorics.Matroid.Closure` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Combinatorics.Matroid.Closure`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Matroid.subtypeClosure.{u_2} {α : Type u_2} (M : Matroid α) :
--|    ClosureOperator ↑(Set.Iic M.E)
--|   The property of being a flat gives rise to a `ClosureOperator` on the subsets of `M.E`, in
--|   which the `IsClosed` sets correspond to flats. (We can't define such an operator on all of
--|   `Set α`, since this would incorrectly force `univ` to always be a flat.)
-- total

--| def Matroid.closure.{u_2} {α : Type u_2} (M : Matroid α) (X : Set α) : Set α
--|   The closure of `X ⊆ M.E` is the intersection of all the flats of `M` containing `X`. A set `X`
--|   that doesn't satisfy `X ⊆ M.E` has the junk value `M.closure X := M.closure (X ∩ M.E)`.
declare_well_defined {α : Type*} (M : Matroid α) (X : Set α) : M.closure X if X ⊆ M.E

/-! ## Tags of operations not declared in this module -/
