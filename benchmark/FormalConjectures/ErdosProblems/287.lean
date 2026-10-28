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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/287.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false

/-! Mirrored from `FormalConjectures/ErdosProblems/287.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

/-!
# Erdős Problem 287

*Reference:* [erdosproblems.com/287](https://www.erdosproblems.com/287)
-/

namespace Erdos287

/-- The maximum gap between consecutive terms of a finite sequence `s : Fin k → ℕ`,
i.e., $\max_{0 \le i < k-1} (s(i+1) - s(i))$. -/
-- port: the dumped conditions had elided proofs `⋯` (written out) and a duplicate `1 ≤ k` under a
-- dummy binder (dropped).
@[well_defined if [(1 : ℕ) ≤ k,
    ∀ (i : Fin (k - 1)), s ⟨i.val, by omega⟩ ≤ s ⟨i.val + 1, by omega⟩]
  by all_goals try wd_conds]
def max_gap (k : ℕ) (s : Fin k → ℕ ) : ℕ  :=
   Finset.sup Finset.univ (fun i : Fin (k - 1) =>
      s  ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩)

/--
Let $k\geq2$. Is it true that, for any distinct integers
$1 < n_1 < \cdots < n_k$ such that $\sum_{i=1}^k \frac{1}{n_i} = 1$,
we must have $\max(n_{i+1} - n_i) \geq 3$?
-/
@[category research open, AMS 11]
theorem erdos_287 : answer(sorry) ↔
    ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1/ (s i : ℝ) = 1 →
    3 ≤ max_gap k s:= by
  sorry

#well_defined_obligations erdos_287
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | omega | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals first
    | exact ‹StrictMono s›.monotone (Fin.mk_le_mk.2 (by omega))
    | (rename_i x _
       have := ‹StrictMono s›.monotone (show (⟨0, by omega⟩ : Fin k) ≤ x from Nat.zero_le _)
       simp only [ne_eq, Nat.cast_eq_zero]
       omega)
  ] erdos_287

/--
The lower bound of $\geq 2$ is equivalent to saying that $1$ is not the sum of reciprocals of
consecutive integers, proved by Erdős [Er32].
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://github.com/Zed-Rez/erdos-287-lean/blob/8bf27b1915ffbd155f071acbc57ba223451dc8ef/P287/gap_full.lean#L276-L281"]
theorem erdos_287.variants.gap_at_least_two :
    ∀ (k : ℕ) (_ : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    2 ≤ max_gap k s := by
  sorry

#well_defined_obligations erdos_287.variants.gap_at_least_two
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | omega | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals first
    | exact ‹StrictMono s›.monotone (Fin.mk_le_mk.2 (by omega))
    | (rename_i x _
       have := ‹StrictMono s›.monotone (show (⟨0, by omega⟩ : Fin k) ≤ x from Nat.zero_le _)
       simp only [ne_eq, Nat.cast_eq_zero]
       omega)
  ] erdos_287.variants.gap_at_least_two

/--
The example $1 = \frac{1}{2}+\frac{1}{3}+\frac{1}{6}$ shows that $3$ would be best possible here:
the sequence $(2, 3, 6)$ is a valid Egyptian fraction representation of $1$ with
`max_gap = 3`.
-/
@[category test, AMS 11]
theorem erdos_287.test.best_possible :
    let s : Fin 3 → ℕ := ![2, 3, 6]
    StrictMono s ∧
    1 < s 0 ∧
    ∑ i : Fin 3, 1 / (s i : ℝ) = 1 ∧
    max_gap 3 s = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · norm_num [Fin.sum_univ_three, max_gap, show (![2, 3, 6] : Fin 3 → ℕ) 0 = 2 from rfl,
      show (![2, 3, 6] : Fin 3 → ℕ) 1 = 3 from rfl,
      show (![2, 3, 6] : Fin 3 → ℕ) 2 = 6 from rfl]
  · rfl

/--
For all large $N$, there exists a prime $p \in [N, 2N]$ such that $\frac{p+1}{2}$ is also prime.

This is an open conjecture. If true, it would imply `erdos_287` for all but at most finitely
many exceptions (see `erdos_287.variants.prime_conjecture_implies`).
-/
@[category research open, AMS 11]
theorem erdos_287.variants.prime_conjecture : answer(sorry) ↔
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ N ≤ p ∧ p ≤ 2 * N ∧ Nat.Prime ((p + 1) / 2) := by
  sorry

-- junk, self-refuting: `(p + 1) / 2` truncates only for the even prime `p = 2`, where it is `1`,
-- which is not prime; so `p = 2` never witnesses the existential.
#well_defined_obligations erdos_287.variants.prime_conjecture
attribute [well_defined] erdos_287.variants.prime_conjecture

/--
The conjecture `erdos_287` would follow for all but at most finitely many exceptions if it were
known that, for all large $N$, there exists a prime $p \in [N, 2N]$ such that $\frac{p+1}{2}$
is also prime.

More precisely: if the prime conjecture holds, then there exists $k_0$ such that for all
$k \geq k_0$, any Egyptian fraction representation of $1$ with $k$ terms and all terms $> 1$
must have $\max(n_{i+1} - n_i) \geq 3$.
-/
@[category textbook, AMS 11]
theorem erdos_287.variants.prime_conjecture_implies : type_of% erdos_287.variants.prime_conjecture →
    ∃ (k₀ : ℕ), ∀ᵉ (k : ℕ) (hk₀ : k₀ ≤ k) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
      3 ≤ max_gap k s := by
  sorry

-- junk, self-refuting: as `erdos_287.variants.prime_conjecture` (in the hypothesis), `(p + 1) / 2`
-- truncates only at `p = 2`, where `Nat.Prime 1` fails.
#well_defined_obligations erdos_287.variants.prime_conjecture_implies
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | omega | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals try first
    | exact ‹StrictMono s›.monotone (Fin.mk_le_mk.2 (by omega))
    | (rename_i x _
       have := ‹StrictMono s›.monotone (show (⟨0, by omega⟩ : Fin k) ≤ x from Nat.zero_le _)
       simp only [ne_eq, Nat.cast_eq_zero]
       omega)
  ] erdos_287.variants.prime_conjecture_implies

end Erdos287
