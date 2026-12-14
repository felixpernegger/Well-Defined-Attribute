module

public import Mathlib.GroupTheory.Perm.Fin
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic
public import WellDefinedMathlib.Mathlib.Order.Filter.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Multiplicity

/-!
# Well-definedness tags for `Mathlib.GroupTheory.Perm.Fin`

The tags that can first be stated in `Mathlib.GroupTheory.Perm.Fin` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Fin.cycleIcc {n : ℕ} (i j : Fin n) : Equiv.Perm (Fin n)
--|   `cycleIcc i j` is the cycle `(i i+1 ... j)` leaving `(0 ... i-1)` and `(j+1 ... n-1)`
--|   unchanged when `i < j` and returning the dummy value `id` when `i > j`. In other words, it
--|   rotates elements in `[i, j]` one step to the right.
-- The docstring calls `id` for `j < i` a "dummy value" (`cycleIcc_def_gt'`).
declare_well_defined {n : ℕ} (i j k : Fin n) : Fin.cycleIcc i j k if i ≤ j

/-! ## Tags of operations not declared in this module -/
