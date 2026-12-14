/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

module

public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

lemma Fin.prod_div_succ {α} [CommGroupWithZero α] {n : ℕ} {f : Fin (n + 1) → α}
    (hf : ∀ i, f i ≠ 0) : ∏ i : Fin n, f i.succ / f i.castSucc = f (Fin.last n) / f 0 := by
  induction n with
  | zero => simp [div_self (hf 0)]
  | succ n ih =>
  have h' := by simpa [-Finset.prod_div_distrib] using @ih (f ∘ Fin.castSucc) (by simp [hf])
  rw [Fin.prod_univ_castSucc, h', mul_comm, div_mul_div_cancel₀ (by grind), Fin.succ_last]

lemma Finset.sum_sub_succ_cancel {α n} [AddCommGroup α] (f : Fin (n + 1) → α) (i : Fin (n + 1)) :
    ∑ j : Fin n with j.castSucc < i, (f j.succ - f j.castSucc) = f i - f 0 := by
  -- WellDefined: proof broken by the Mathlib bump (v4.35.0-rc2), sorried.
  sorry
