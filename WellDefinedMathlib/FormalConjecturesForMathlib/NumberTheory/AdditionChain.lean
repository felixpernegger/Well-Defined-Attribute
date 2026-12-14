module

public import FormalConjecturesForMathlib.NumberTheory.AdditionChain
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Image
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.AdditionChain`

The tags that can first be stated in `FormalConjecturesForMathlib.NumberTheory.AdditionChain` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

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

/-! ## Tags of operations not declared in this module -/
