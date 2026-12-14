module

public import Mathlib.GroupTheory.Nilpotent
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
public import WellDefinedMathlib.Mathlib.Algebra.Order.Floor.Defs
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic
public import WellDefinedMathlib.Mathlib.GroupTheory.Exponent

/-!
# Well-definedness tags for `Mathlib.GroupTheory.Nilpotent`

The tags that can first be stated in `Mathlib.GroupTheory.Nilpotent` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Group.nilpotencyClass.{u_1} (G : Type u_1) [Group G] : ℕ
--|   The nilpotency class of a nilpotent group is the smallest natural `n` such that the `n`-th
--|   term of the upper central series is `G`. If `G` is not nilpotent then the nilpotency class
--|   takes the junk value 0.
declare_well_defined (G : Type*) [Group G] : Group.nilpotencyClass G if Group.IsNilpotent G

--| def AddGroup.nilpotencyClass.{u_1} (G : Type u_1) [AddGroup G] : ℕ
--|   The nilpotency class of a nilpotent additive group is the smallest natural `n` such that the
--|   `n`-th term of the upper central series is `G`. If `G` is not nilpotent then the nilpotency
--|   class takes the junk value 0.
declare_well_defined (G : Type*) [AddGroup G] : AddGroup.nilpotencyClass G if AddGroup.IsNilpotent G

/-! ## Tags of operations not declared in this module -/
