module

public import Mathlib.GroupTheory.Perm.Fin
import all Mathlib.GroupTheory.Perm.Fin
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import WellDefinedMathlib.Mathlib.Data.Finset.Sym
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic
public import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
public import WellDefinedMathlib.Mathlib.GroupTheory.Perm.Sign
public import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Maps

/-!
# Well-definedness tags for `Mathlib.GroupTheory.Perm.Fin`

Mirror of `Mathlib.GroupTheory.Perm.Fin` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.GroupTheory.Perm.Fin`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Equiv.Perm.decomposeFin {n : ℕ} :
--|    Equiv.Perm (Fin n.succ) ≃ Fin n.succ × Equiv.Perm (Fin n)
--|   Permutations of `Fin (n + 1)` are equivalent to fixing a single `Fin (n + 1)` and permuting
--|   the remaining with a `Perm (Fin n)`. The fixed `Fin (n + 1)` is swapped with `0`. (See also
--|   `Equiv.Perm.decomposeFin'` for a slightly different bijection.)
-- total

--| def Fin.cycleRange {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n)
--|   `Fin.cycleRange i` is the cycle `(0 1 2 ... i)` leaving `(i+1 ... (n-1))` unchanged.
-- total

--| def Fin.cycleIcc {n : ℕ} (i j : Fin n) : Equiv.Perm (Fin n)
--|   `cycleIcc i j` is the cycle `(i i+1 ... j)` leaving `(0 ... i-1)` and `(j+1 ... n-1)`
--|   unchanged when `i < j` and returning the dummy value `id` when `i > j`. In other words, it
--|   rotates elements in `[i, j]` one step to the right.
-- The docstring calls `id` for `j < i` a "dummy value" (`cycleIcc_def_gt'`).
declare_well_defined {n : ℕ} (i j k : Fin n) : Fin.cycleIcc i j k if i ≤ j

--| def Equiv.Perm.decomposeFin'Symm {n : ℕ} (i : Fin (n + 2))
--|    (σ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin (n + 2))
--|   Given `i : Fin (n + 2)` and `σ : Perm (Fin (n + 1)`, this is the permutation of `Fin (n + 2)`
--|   which sends `0` to `i` and `j.succ` to `i.succAbove (σ j)`.
-- total

--| def Equiv.Perm.decomposeFin' {n : ℕ} :
--|    Equiv.Perm (Fin (n + 2)) ≃ Fin (n + 2) × Equiv.Perm (Fin (n + 1))
--|   A bijection between `Perm (Fin (n + 2))` and `Fin (n + 2) × Perm (Fin (n + 1))`. The inverse
--|   map sends `⟨i, σ⟩` (with `i : Fin (n + 2)` and `σ : Perm (Fin (n + 1)`) to `decomposeFin'Symm
--|   i σ` which sends `0` to `i` and `j.succ` to `i.succAbove (σ j)`. (This bijection is slightly
--|   different from `Equiv.Perm.decomposeFin`.)
-- total

/-! ## Tags of operations not declared in this module -/
