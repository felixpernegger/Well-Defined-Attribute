module

public import FormalConjecturesForMathlib.NumberTheory.AdditionChain
import all FormalConjecturesForMathlib.NumberTheory.AdditionChain
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Max
public import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic
public import WellDefinedMathlib.Mathlib.Order.Interval.Multiset

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.AdditionChain`

Mirror of `FormalConjecturesForMathlib.NumberTheory.AdditionChain` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.AdditionChain`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def IsAdditionChain (c : List ℕ) : Prop
--|   An *addition chain* is a strictly increasing sequence $1 = a_0 < a_1 < \cdots < a_r$ in which
--|   every entry after the first is the sum of two (not necessarily distinct) earlier entries.
--|
--|   `IsAdditionChain c` asserts that the list $c$ is such a chain: it starts at $1$, is strictly
--|   increasing, and every entry other than $1$ is a sum of two entries of $c$.
-- total

--| def additionChainLength (n : ℕ) : ℕ
--|   The *length* $\ell(n)$ of $n$: the minimal number of addition steps (the number of entries
--|   minus one) over all addition chains ending at $n$.
-- `sInf` in `ℕ`: no addition chain ends at `0` (chains start at `1` and increase), so
-- `additionChainLength 0` is the junk `sInf ∅ = 0`. Every `n ≥ 1` has a chain.
declare_well_defined (n : ℕ) : additionChainLength n if n ≠ 0 by
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h_wd
    refine ⟨k, List.range' 1 (k + 1), ⟨?_, ?_, ?_⟩, ?_, by simp⟩
    · rfl
    · exact List.pairwise_lt_range'
    · intro x hx hx1
      simp only [List.mem_range'_1] at hx
      exact ⟨x - 1, by simp only [List.mem_range'_1]; omega, 1, by simp [List.mem_range'_1],
        by omega⟩
    · simp [List.getLast?_eq_getLast_of_ne_nil]
  · exact ⟨0, fun _ _ => Nat.zero_le _⟩

--| def additionChainSteps (n : ℕ) : Set ℕ
--|   The set of step counts realised by chains ending at `n`.
-- total

/-! ## Tags of operations not declared in this module -/
