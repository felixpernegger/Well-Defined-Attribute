/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjecturesUtil
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/885.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 885

*References:*
- [erdosproblems.com/885](https://www.erdosproblems.com/885)
- [ErRo97] Erdős, P. and Rosenfeld, M., The factor-difference set of integers. (1997)
- [Ji99] Jiménez-Urroz, J., A note on a conjecture of Erdős and {R}osenfeld. (1999)
- [Br19] Bremner, A., On a problem of Erdős related to common factor differences. (2019)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/885.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Nat Set Finset

namespace Erdos885

/--
For integer $n \geq 1$ we define the factor difference set of $n$ by
$D(n) = \{|a-b| : n=ab\}$.
-/
@[well_defined]
def factorDifferenceSet (n : ℕ) : Set ℕ :=
  {d | ∃ a b : ℕ, n = a * b ∧ (d : ℤ) = |(a : ℤ) - b|}

/--
Is it true that, for every $k \geq 1$, there exist integers $N_1 < \dots < N_k$ such that
$|\cap_i D(N_i)| \geq k$?
-/
@[category research open, AMS 11]
theorem erdos_885 : answer(sorry) ↔ ∀ k ≥ 1,
    ∃ Ns : Finset ℕ,
      (∀ n ∈ Ns, 1 ≤ n) ∧
      Ns.card = k ∧
      (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ k := by
  sorry

#well_defined_obligations erdos_885
attribute [well_defined by
  all_goals
    obtain ⟨n0, hn0⟩ : Ns.Nonempty := Finset.card_pos.mp (by omega)
    have h1 : 1 ≤ n0 := ‹∀ n ∈ Ns, 1 ≤ n› n0 hn0
    refine (Set.finite_Iic n0).subset fun d hd => ?_
    obtain ⟨a, b, hab, hd⟩ := Set.mem_iInter₂.mp hd n0 hn0
    have ha : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simp at hab; omega)
    have hb : 1 ≤ b := Nat.pos_of_ne_zero (by rintro rfl; simp at hab; omega)
    have : (d : ℤ) ≤ a * b := by
      rw [hd]; rcases abs_cases ((a : ℤ) - b) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
    rw [Set.mem_Iic, hab]; exact_mod_cast this
  ] erdos_885

/--
Erdős and Rosenfeld [ErRo97] proved this is true for $k=2$.
-/
@[category research solved, AMS 11]
theorem erdos_885.variants.k_eq_2 :
    ∃ Ns : Finset ℕ,
      (∀ n ∈ Ns, 1 ≤ n) ∧
      Ns.card = 2 ∧
      (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ 2 := by
  sorry

#well_defined_obligations erdos_885.variants.k_eq_2
attribute [well_defined by
  all_goals
    obtain ⟨n0, hn0⟩ : Ns.Nonempty := Finset.card_pos.mp (by omega)
    have h1 : 1 ≤ n0 := ‹∀ n ∈ Ns, 1 ≤ n› n0 hn0
    refine (Set.finite_Iic n0).subset fun d hd => ?_
    obtain ⟨a, b, hab, hd⟩ := Set.mem_iInter₂.mp hd n0 hn0
    have ha : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simp at hab; omega)
    have hb : 1 ≤ b := Nat.pos_of_ne_zero (by rintro rfl; simp at hab; omega)
    have : (d : ℤ) ≤ a * b := by
      rw [hd]; rcases abs_cases ((a : ℤ) - b) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
    rw [Set.mem_Iic, hab]; exact_mod_cast this
  ] erdos_885.variants.k_eq_2

/--
Jiménez-Urroz [Ji99] proved this for $k=3$.
-/
@[category research solved, AMS 11]
theorem erdos_885.variants.k_eq_3 :
    ∃ Ns : Finset ℕ,
      (∀ n ∈ Ns, 1 ≤ n) ∧
      Ns.card = 3 ∧
      (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ 3 := by
  sorry

#well_defined_obligations erdos_885.variants.k_eq_3
attribute [well_defined by
  all_goals
    obtain ⟨n0, hn0⟩ : Ns.Nonempty := Finset.card_pos.mp (by omega)
    have h1 : 1 ≤ n0 := ‹∀ n ∈ Ns, 1 ≤ n› n0 hn0
    refine (Set.finite_Iic n0).subset fun d hd => ?_
    obtain ⟨a, b, hab, hd⟩ := Set.mem_iInter₂.mp hd n0 hn0
    have ha : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simp at hab; omega)
    have hb : 1 ≤ b := Nat.pos_of_ne_zero (by rintro rfl; simp at hab; omega)
    have : (d : ℤ) ≤ a * b := by
      rw [hd]; rcases abs_cases ((a : ℤ) - b) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
    rw [Set.mem_Iic, hab]; exact_mod_cast this
  ] erdos_885.variants.k_eq_3

/--
Bremner [Br19] proved this for $k=4$.
-/
@[category research solved, AMS 11]
theorem erdos_885.variants.k_eq_4 :
    ∃ Ns : Finset ℕ,
      (∀ n ∈ Ns, 1 ≤ n) ∧
      Ns.card = 4 ∧
      (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ 4 := by
  sorry

#well_defined_obligations erdos_885.variants.k_eq_4
attribute [well_defined by
  all_goals
    obtain ⟨n0, hn0⟩ : Ns.Nonempty := Finset.card_pos.mp (by omega)
    have h1 : 1 ≤ n0 := ‹∀ n ∈ Ns, 1 ≤ n› n0 hn0
    refine (Set.finite_Iic n0).subset fun d hd => ?_
    obtain ⟨a, b, hab, hd⟩ := Set.mem_iInter₂.mp hd n0 hn0
    have ha : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simp at hab; omega)
    have hb : 1 ≤ b := Nat.pos_of_ne_zero (by rintro rfl; simp at hab; omega)
    have : (d : ℤ) ≤ a * b := by
      rw [hd]; rcases abs_cases ((a : ℤ) - b) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
    rw [Set.mem_Iic, hab]; exact_mod_cast this
  ] erdos_885.variants.k_eq_4

end Erdos885
