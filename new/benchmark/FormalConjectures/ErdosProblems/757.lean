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

-- port: ported from `old/benchmark/FormalConjectures/ErdosProblems/757.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 757

*References:*
 - [erdosproblems.com/757](https://www.erdosproblems.com/757)
 - [GyLe95] Gyárfás, András and Lehel, Jenő, Linear sets with five distinct differences among any
    four elements. J. Combin. Theory Ser. B (1995), 108-118.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/757.lean` (formal-conjectures) by
`old/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`old/benchmark/README.md` for the source and the markers, and
`old/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open scoped Pointwise
open Filter

namespace Erdos757

/-- We say that `c` is admissible if, for any finite set `A` such that every four-element
subset `B` determines at least five positive differences, there exists a Sidon subset `S`
of size at least `c * A.ncard`. The difference condition is equivalent to
`11 ≤ (B - B).ncard`. -/
@[well_defined]
def IsAdmissible (c : ℝ) : Prop := ∀ {A : Set ℝ}, A.Finite → (∀ B ⊆ A,
  B.ncard = 4 → 11 ≤ (B - B).ncard) → ∃ S ⊆ A, IsSidon S ∧ c * A.ncard ≤ (S.ncard : ℝ)

/-- What is the supremum of the set of admissible numbers? -/
@[category research open, AMS 5]
theorem erdos_757 {A : Set ℝ} :
    answer(sorry) = sSup {c | IsAdmissible c} := by
  sorry

#well_defined_obligations erdos_757
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot
  all_goals try exact Set.Finite.subset (by assumption) (by assumption)
  all_goals try (have hB := Set.Finite.subset (by assumption) (by assumption); exact hB.sub hB)
  · exact ⟨0, fun _ _ => ⟨∅, Set.empty_subset _, fun _ h => h.elim, by simp⟩⟩
  · refine ⟨1, fun c hc => ?_⟩
    have hc' : IsAdmissible c := hc
    obtain ⟨S, hS, -, h⟩ := @hc' {0} (Set.finite_singleton 0) fun B hB h4 => by
      have := Set.ncard_le_ncard hB (Set.finite_singleton 0)
      simp at this; omega
    have : S.ncard ≤ 1 := (Set.ncard_le_ncard hS (Set.finite_singleton 0)).trans (by simp)
    simp at h
    exact h.trans (by exact_mod_cast this)
  ] erdos_757

/-- The supremum is strictly larger than `1 / 2`, which is proved in [GyLe95]. -/
@[category research solved, AMS 5]
theorem erdos_757.variants.lowerBound {A : Set ℝ} : 1 / (2 : ℝ) < sSup {c | IsAdmissible c} := by
  sorry

#well_defined_obligations erdos_757.variants.lowerBound
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot
  all_goals try exact Set.Finite.subset (by assumption) (by assumption)
  all_goals try (have hB := Set.Finite.subset (by assumption) (by assumption); exact hB.sub hB)
  · exact ⟨0, fun _ _ => ⟨∅, Set.empty_subset _, fun _ h => h.elim, by simp⟩⟩
  · refine ⟨1, fun c hc => ?_⟩
    have hc' : IsAdmissible c := hc
    obtain ⟨S, hS, -, h⟩ := @hc' {0} (Set.finite_singleton 0) fun B hB h4 => by
      have := Set.ncard_le_ncard hB (Set.finite_singleton 0)
      simp at this; omega
    have : S.ncard ≤ 1 := (Set.ncard_le_ncard hS (Set.finite_singleton 0)).trans (by simp)
    simp at h
    exact h.trans (by exact_mod_cast this)
  ] erdos_757.variants.lowerBound

/-- In [GyLe95], the authors also prove that the supremum is smaller than `3 / 5`. -/
@[category research solved, AMS 5]
theorem erdos_757.variants.upperBound {A : Set ℝ} : sSup {c | IsAdmissible c} < 3 / (5 : ℝ) := by
  sorry

#well_defined_obligations erdos_757.variants.upperBound
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot
  all_goals try exact Set.Finite.subset (by assumption) (by assumption)
  all_goals try (have hB := Set.Finite.subset (by assumption) (by assumption); exact hB.sub hB)
  · exact ⟨0, fun _ _ => ⟨∅, Set.empty_subset _, fun _ h => h.elim, by simp⟩⟩
  · refine ⟨1, fun c hc => ?_⟩
    have hc' : IsAdmissible c := hc
    obtain ⟨S, hS, -, h⟩ := @hc' {0} (Set.finite_singleton 0) fun B hB h4 => by
      have := Set.ncard_le_ncard hB (Set.finite_singleton 0)
      simp at this; omega
    have : S.ncard ≤ 1 := (Set.ncard_le_ncard hS (Set.finite_singleton 0)).trans (by simp)
    simp at h
    exact h.trans (by exact_mod_cast this)
  ] erdos_757.variants.upperBound

end Erdos757
