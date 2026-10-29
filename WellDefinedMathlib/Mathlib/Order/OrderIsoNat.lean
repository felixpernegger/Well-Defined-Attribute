module

public import Mathlib.Order.OrderIsoNat
import all Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Max
public import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
public import WellDefinedMathlib.Mathlib.Data.Nat.Bits
public import WellDefinedMathlib.Mathlib.Data.PNat.Notation
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic
public import WellDefinedMathlib.Mathlib.Order.Interval.Multiset

/-!
# Well-definedness tags for `Mathlib.Order.OrderIsoNat`

Mirror of `Mathlib.Order.OrderIsoNat` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Order.OrderIsoNat`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def RelEmbedding.natLT.{u_1} {α : Type u_1} {r : α → α → Prop} [IsStrictOrder α r]
--|    (f : ℕ → α) (H : ∀ (n : ℕ), r (f n) (f (n + 1))) : (fun x1 x2 ↦ x1 < x2) ↪r r
--|   If `f` is a strictly `r`-increasing sequence, then this returns `f` as an order embedding.
-- total

--| def RelEmbedding.natGT.{u_1} {α : Type u_1} {r : α → α → Prop} [IsStrictOrder α r]
--|    (f : ℕ → α) (H : ∀ (n : ℕ), r (f (n + 1)) (f n)) : (fun x1 x2 ↦ x1 > x2) ↪r r
--|   If `f` is a strictly `r`-decreasing sequence, then this returns `f` as an order embedding.
-- total

--| def Nat.orderEmbeddingOfSet (s : Set ℕ) [Infinite ↑s] [DecidablePred fun x ↦ x ∈ s] :
--|    ℕ ↪o ℕ
--|   An order embedding from `ℕ` to itself with a specified range
-- total

--| def Nat.Subtype.orderIsoOfNat (s : Set ℕ) [Infinite ↑s] : ℕ ≃o ↑s
--|   `Nat.Subtype.ofNat` as an order isomorphism between `ℕ` and an infinite subset. See also
--|   `Nat.nth` for a version where the subset may be finite.
-- total

--| def monotonicSequenceLimitIndex.{u_1} {α : Type u_1} [Preorder α] (a : ℕ →o α) : ℕ
--|   Given an eventually-constant monotone sequence `a₀ ≤ a₁ ≤ a₂ ≤ ...` in a partially-ordered
--|   type, `monotonicSequenceLimitIndex a` is the least natural number `n` for which `aₙ` reaches
--|   the constant value. For sequences that are not eventually constant,
--|   `monotonicSequenceLimitIndex a` is defined, but is a junk value.
declare_well_defined {α : Type*} [Preorder α] (a : ℕ →o α) :
    monotonicSequenceLimitIndex a if ∃ n, ∀ m, n ≤ m → a n = a m by
  · exact h_wd
  · exact ⟨0, fun n _ => Nat.zero_le n⟩

--| def monotonicSequenceLimit.{u_1} {α : Type u_1} [Preorder α] (a : ℕ →o α) : α
--|   The constant value of an eventually-constant monotone sequence `a₀ ≤ a₁ ≤ a₂ ≤ ...` in a
--|   partially-ordered type.
declare_well_defined {α : Type*} [Preorder α] (a : ℕ →o α) :
    monotonicSequenceLimit a if ∃ n, ∀ m, n ≤ m → a n = a m by
  · exact h_wd

/-! ## Tags of operations not declared in this module -/
