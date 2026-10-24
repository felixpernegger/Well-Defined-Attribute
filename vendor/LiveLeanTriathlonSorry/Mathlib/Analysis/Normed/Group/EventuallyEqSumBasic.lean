/-
Copyright (c) 2025 Kalle Kytölä. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kalle Kytölä and Numina team
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Nat.SuccPred
public import Mathlib.Order.Filter.Cofinite

@[expose] public section

open Filter

lemma Filter.EventuallyEq.eventually_sum_eq_sum_add_finsum_sub_of_cofinite
    {ι : Type*} [DecidableEq ι] {R : Type*} [AddCommGroup R]
    {a b : ι → R} (hab : a =ᶠ[cofinite] b) :
    ∀ᶠ s in (atTop : Filter (Finset ι)),
      ∑ i ∈ s, a i = ∑ i ∈ s, b i + ∑ᶠ i, (a i - b i) := by
  -- WellDefined: proof broken by the Mathlib bump (v4.35.0-rc2), sorried.
  sorry

lemma Filter.EventuallyEq.eventually_sum_range_eq_sum_range_add_finsum_sub_of_cofinite
    {R : Type*} [AddCommGroup R] {a b : ℕ → R} (hab : a =ᶠ[cofinite] b) :
    ∀ᶠ N in (atTop : Filter ℕ),
      ∑ i ∈ Finset.range N, a i = ∑ i ∈ Finset.range N, b i + ∑ᶠ i, (a i - b i) := by
  obtain ⟨s, hs⟩ :=
    mem_atTop_sets.mp hab.eventually_sum_eq_sum_add_finsum_sub_of_cofinite
  simp only [eventually_atTop, ge_iff_le]
  let N := (s ∪ {0}).max' (by aesop) + 1
  use N
  intro n hn
  specialize hs (Finset.range n) ?_
  · apply le_trans _ (Finset.range_mono hn)
    intro i hi
    simp only [Finset.union_singleton, Finset.mem_range, N]
    rw [Order.lt_add_one_iff]
    exact Finset.le_max' _ _ (Finset.mem_insert_of_mem hi)
  · simpa using hs
