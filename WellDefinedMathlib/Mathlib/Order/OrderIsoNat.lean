module

public import Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Image
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Order.OrderIsoNat`

The tags that can first be stated in `Mathlib.Order.OrderIsoNat` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def monotonicSequenceLimitIndex.{u_1} {α : Type u_1} [Preorder α] (a : ℕ →o α) : ℕ
--|   Given an eventually-constant monotone sequence `a₀ ≤ a₁ ≤ a₂ ≤ ...` in a partially-ordered
--|   type, `monotonicSequenceLimitIndex a` is the least natural number `n` for which `aₙ` reaches
--|   the constant value. For sequences that are not eventually constant,
--|   `monotonicSequenceLimitIndex a` is defined, but is a junk value.
declare_well_defined {α : Type*} [Preorder α] (a : ℕ →o α) :
    monotonicSequenceLimitIndex a if ∃ n, ∀ m, n ≤ m → a n = a m by
  · exact h_wd

--| def monotonicSequenceLimit.{u_1} {α : Type u_1} [Preorder α] (a : ℕ →o α) : α
--|   The constant value of an eventually-constant monotone sequence `a₀ ≤ a₁ ≤ a₂ ≤ ...` in a
--|   partially-ordered type.
declare_well_defined {α : Type*} [Preorder α] (a : ℕ →o α) :
    monotonicSequenceLimit a if ∃ n, ∀ m, n ≤ m → a n = a m by
  · exact h_wd

/-! ## Tags of operations not declared in this module -/
