/-
Copyright 2025 The Formal Conjectures Authors.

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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/321.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 321

*Reference:* [erdosproblems.com/321](https://www.erdosproblems.com/321)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/321.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter Real

open scoped Finset

namespace Erdos321

/--
Let $R(N)$ be the size of the largest $A\subseteq\{1, ..., N\}$ such that all sums
$\sum_{n\in S} \frac{1}{n}$ are distinct for $S\subseteq A$.
-/
@[well_defined if [∀ (x : ℕ), ∀ A ⊆ Finset.Icc (1 : ℕ) N, ∀ (S : Finset ℕ), ∀ x ∈ S, (↑x : ℚ) ≠ (0 : ℚ),
    Set.Nonempty (α := ℕ) {x : ℕ | ∃ (A : Finset ℕ) (_ : A ⊆ Finset.Icc (1 : ℕ) N) (_ : Set.InjOn (β := ℚ) (fun (S : Finset ℕ) ↦ ∑ n ∈ S, (1 : ℚ) / (↑n : ℚ)) (↑A.powerset : Set (Finset ℕ))), #A = x},
    BddAbove (α := ℕ) {x : ℕ | ∃ (A : Finset ℕ) (_ : A ⊆ Finset.Icc (1 : ℕ) N) (_ : Set.InjOn (β := ℚ) (fun (S : Finset ℕ) ↦ ∑ n ∈ S, (1 : ℚ) / (↑n : ℚ)) (↑A.powerset : Set (Finset ℕ))), #A = x}]
  by all_goals try wd_conds]
noncomputable def R (N : ℕ) : ℕ :=
  sSup { #A | (A) (_ : A ⊆ Finset.Icc 1 N)
      (_ : Set.InjOn (fun (S : Finset ℕ) ↦ ∑ n ∈ S, (1 : ℚ) / n) A.powerset) }

/--
Let $R(N)$ be the size of the largest $A\subseteq\{1, ..., N\}$ such that all sums
$\sum_{n\in S} \frac{1}{n}$ are distinct for $S\subseteq A$. What is $R(N)$?
-/
@[category research open, AMS 11]
theorem erdos_321 (N : ℕ) :
    R N = answer(sorry) := by
  sorry

-- junk, benign: `R`'s lambda `S ↦ ∑ n ∈ S, 1 / n` is checked for every `S`, but `Set.InjOn` only
-- applies it to `S ⊆ A ⊆ Icc 1 N`, where `n ≠ 0`.
#well_defined_obligations erdos_321
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals try exact ⟨0, ∅, Finset.empty_subset _, by simp, rfl⟩
  all_goals try exact ⟨N, by rintro _ ⟨A, hA, _, rfl⟩; simpa using Finset.card_le_card hA⟩
  ] erdos_321

/-
Formalisation note: it's possible that solution to `erdos_321` needs to be
expressed asymptotically. To handle this we include `IsTheta`, `IsBigO`
and `IsLittleO` variants below. Since a solution is not known this necessitates
the use of an `answer(sorry)` placeholder. Trivial or sub-optimal solutions
will therefore exist to the asymptotic formalisations. A true solution to
the asymptotic variants should have a degree of optimality or non-triviality to it.
-/

/--
Let $R(N)$ be the size of the largest $A\subseteq\{1, ..., N\}$ such that all sums
$\sum_{n\in S} \frac{1}{n}$ are distinct for $S\subseteq A$. What is $\Theta(R(N))$?
-/
@[category research open, AMS 11]
theorem erdos_321.variants.isTheta :
    (fun N ↦ (R N : ℝ)) =Θ[atTop] (answer(sorry) : ℕ → ℝ) := by
  sorry

#well_defined_obligations erdos_321.variants.isTheta
attribute [well_defined by all_goals try wd_eventually] erdos_321.variants.isTheta

/--
Let $R(N)$ be the size of the largest $A\subseteq\{1, ..., N\}$ such that all sums $\sum_{n\in S} \frac{1}{n}$ are distinct for $S\subseteq A$. Find the simplest $g(N)$ such that $R(N) = O(g(N))$.
-/
@[category research open, AMS 11]
theorem erdos_321.variants.isBigO :
    (fun N ↦ (R N : ℝ)) =O[atTop] (answer(sorry) : ℕ → ℝ) := by
  sorry

#well_defined_obligations erdos_321.variants.isBigO
attribute [well_defined by all_goals try wd_eventually] erdos_321.variants.isBigO

/--
Let $R(N)$ be the size of the largest $A\subseteq\{1, ..., N\}$ such that all sums $\sum_{n\in S} \frac{1}{n}$ are distinct for $S\subseteq A$. Find the simplest $g(N)$ such that $R(N) = o(g(N))$.
-/
@[category research open, AMS 11]
theorem erdos_321.variants.isLittleO :
    (fun N ↦ (R N : ℝ)) =o[atTop] (answer(sorry) : ℕ → ℝ) := by
  sorry

#well_defined_obligations erdos_321.variants.isLittleO
attribute [well_defined by all_goals try wd_eventually] erdos_321.variants.isLittleO

/--
Let $R(N)$ be the maximal such size. Results of Bleicher and Erdős from [BlEr75] and [BlEr76b] imply that
$$
\frac{N}{\log N} \prod_{i=3}^{k} \log_i N \le R(N),
$$
valid for any $k \ge 4$ with $\log_k N \ge k$ and any $r \ge 1$ with $\log_{2r} N \ge 1$. (In these bounds $\log_i n$ denotes the $i$-fold iterated logarithm.)

[BlEr75] Bleicher, M. N. and Erdős, P., _The number of distinct subsums of $\sum \sb{1}\spN\,1/i$_. Math. Comp. (1975), 29-42.
[BlEr76b] Bleicher, Michael N. and Erdős, Paul, _Denominators of Egyptian fractions. II_. Illinois J. Math. (1976), 598-613.
-/
@[category research solved, AMS 11]
theorem erdos_321.variants.lower (N k : ℕ) (hk : 4 ≤ k) (hkN : k ≤ log^[k] N) :
    N / log N * ∏ i ∈ Finset.Icc 3 k, (log^[i] N) ≤ R N := by
  sorry

-- JUNK, missing hypothesis: `k ≤ log^[k] N` does not force `1 < log^[i] N` for `i < k` (as `upper`
-- does): `log x = log |x|` for `x ≤ 0`, so it can hold by junk, via an iterate near `0` (then a factor
-- of the product is near `0` too, so the bound likely survives). `R`'s lambda: as `erdos_321`.
#well_defined_obligations erdos_321.variants.lower
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals try exact ⟨0, ∅, Finset.empty_subset _, by simp, rfl⟩
  all_goals try exact ⟨N, by rintro _ ⟨A, hA, _, rfl⟩; simpa using Finset.card_le_card hA⟩
  all_goals try
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      have : (k : ℝ) ≤ 0 := by simpa [Function.iterate_fixed Real.log_zero] using hkN
      norm_cast at this
      omega
    · exact_mod_cast h0
  all_goals try
    intro h
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply, h, Function.iterate_fixed Real.log_zero] at hkN
    exact absurd hkN (not_le.2 (by positivity))
  ] erdos_321.variants.lower

/--
Let $R(N)$ be the maximal such size. Results of Bleicher and Erdős from [BlEr75] and [BlEr76b] imply that
$$
R(N) \le \frac{1}{\log 2} \log_r N \left( \frac{N}{\log N} \prod_{i=3}^{r} \log_i N \right),
$$
valid for any $k \ge 4$ with $\log_k N \ge k$ and any $r \ge 1$ with $\log_{2r} N \ge 1$. (In these bounds $\log_i n$ denotes the $i$-fold iterated logarithm.)

Since `Real.log` is defined on all of $\mathbb{R}$, the condition $\log_{2r} N \ge 1$ is
formalised as $\log_i N \ge 1$ for all $i \le 2r$, which is equivalent to it for the
genuine iterated logarithm and ensures that every intermediate iterate is positive.

[BlEr75] Bleicher, M. N. and Erdős, P., _The number of distinct subsums of $\sum \sb{1}\spN\,1/i$_. Math. Comp. (1975), 29-42.
[BlEr76b] Bleicher, Michael N. and Erdős, Paul, _Denominators of Egyptian fractions. II_. Illinois J. Math. (1976), 598-613.
-/
@[category research solved, AMS 11]
theorem erdos_321.variants.upper (N r : ℕ) (hr : 1 ≤ r) (hrN : ∀ i ≤ 2 * r, 1 ≤ log^[i] N) :
    R N ≤ 1 / log 2 * log^[r] N * N / log N * ∏ i ∈ Finset.Icc 3 r, (log^[i] N) := by
  sorry

-- self-guarding: the positivity of the iterates inside `1 ≤ log^[i] N` is checked per `i`, but
-- `hrN` also asserts `1 ≤ log^[j] N` for every `j < i`. `R`'s lambda: as `erdos_321`.
#well_defined_obligations erdos_321.variants.upper
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals try exact ⟨0, ∅, Finset.empty_subset _, by simp, rfl⟩
  all_goals try exact ⟨N, by rintro _ ⟨A, hA, _, rfl⟩; simpa using Finset.card_le_card hA⟩
  all_goals try
    have h1 := hrN 1 (by omega)
    simp only [Function.iterate_one] at h1
    first
      | (intro h; rw [h] at h1; norm_num at h1)
      | (rcases Nat.eq_zero_or_pos N with h0 | h0
         · subst h0; norm_num at h1
         · exact_mod_cast h0)
  ] erdos_321.variants.upper

end Erdos321
