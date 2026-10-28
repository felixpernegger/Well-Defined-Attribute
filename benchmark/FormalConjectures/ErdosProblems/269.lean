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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/269.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 269

*Reference:* [erdosproblems.com/269](https://www.erdosproblems.com/269)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/269.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos269
/--
A positive integer $n$ has all its prime factors in the set $P$.
By convention, $1$ satisfies this for any $P$ as it has no prime divisors.
-/
@[well_defined]
def HasPrimeFactorsIn (P : Set ℕ) (n : ℕ) : Prop :=
  n > 0 ∧ ∀ p, p.Prime → p ∣ n → p ∈ P

/--
The infinite, strictly increasing sequence $\{a_0, a_1, \dots\}$ of integers
whose prime factors all belong to $P$.
-/
@[well_defined _ x1 if [(↑x1 : ℕ∞) < (Set.ofPred (Erdos269.HasPrimeFactorsIn P)).encard]
  by all_goals try wd_conds]
noncomputable def a (P : Set ℕ) : ℕ → ℕ := Nat.nth <| HasPrimeFactorsIn P

/--
The $n$-th partial least common multiple, $[a_0, \dots, a_{n-1}]$, which is
the LCM of the first $n$ integers in the sequence.
-/
@[well_defined if [∀ (a : ℕ), well_defined% (Erdos269.a P a)]
  by all_goals try wd_conds]
noncomputable def partialLcm (P : Set ℕ) (n : ℕ) : ℕ :=
  -- We take the LCM of `{a P 0, ..., a P n}`.
  (Finset.range n).lcm (a P)

/--
The sum $\sum_{n=1}^\infty \frac{1}{[a_0,\ldots,a_{n - 1}]}$.
-/
@[well_defined if [∀ (n : ℕ), well_defined% (Erdos269.partialLcm P n),
    ∀ (n : ℕ), (↑(Erdos269.partialLcm P n) : ℝ) ≠ (0 : ℝ),
    Summable (α := ℝ) fun (n : ℕ) ↦ (1 : ℝ) / (↑(Erdos269.partialLcm P n) : ℝ)]
  by
    all_goals try wd_eventually
    wd_pointwise
    all_goals try wd_conds]
noncomputable def series (P : Set ℕ) : ℝ :=  ∑' n, (1 : ℝ) / (partialLcm P n)

/--
Let $P$ be a finite set of primes with $|P| \ge 2$ and let
$\{a_1 < a_2 < \dots\}$ be the set of positive integers whose prime factors
are all in $P$. Is the sum
$$ \sum_{n=1}^\infty \frac{1}{[a_1,\ldots,a_n]} $$
rational?
-/
@[category research open, AMS 11]
theorem erdos_269.variants.rational : answer(sorry) ↔
    ∀ᵉ (P : Finset ℕ) (h : ∀ p ∈ P, p.Prime) (h_card : P.card ≥ 2),
    ∃ (q : ℚ), q = (series (P : Set ℕ)) := by
  sorry

#well_defined_obligations erdos_269.variants.rational
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  -- sorry: `P ≠ ∅`, so the `P`-smooth numbers (powers of `p ∈ P`) are infinite, `a P n > 0`, the
  -- `lcm`s are positive and grow fast enough (`≥ ∏_{p ∈ P} p ^ ⌊log_p a⌋`) for convergence.
  all_goals sorry
  ] erdos_269.variants.rational

/--
Let $P$ be a finite set of primes with $|P| \ge 2$ and let
$\{a_1 < a_2 < \dots\}$ be the set of positive integers whose prime factors
are all in $P$. Is the sum
$$ \sum_{n=1}^\infty \frac{1}{[a_1,\ldots,a_n]} $$
irrational?
-/
@[category research open, AMS 11]
theorem erdos_269.variants.irrational : answer(sorry) ↔
    ∀ᵉ (P : Finset ℕ) (h : ∀ p ∈ P, p.Prime) (h_card : P.card ≥ 2),
    Irrational (series (P : Set ℕ)) := by
  sorry

#well_defined_obligations erdos_269.variants.irrational
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  -- sorry: `P ≠ ∅`, so the `P`-smooth numbers (powers of `p ∈ P`) are infinite, `a P n > 0`, the
  -- `lcm`s are positive and grow fast enough (`≥ ∏_{p ∈ P} p ^ ⌊log_p a⌋`) for convergence.
  all_goals sorry
  ] erdos_269.variants.irrational

/--
This theorem addresses the case where the set of primes $P$ is infinite. In this case the sum is
irrational.
-/
@[category research solved, AMS 11]
theorem erdos_269.variants.infinite (P : Set ℕ) (h : ∀ p ∈ P, p.Prime) (h_inf : P.Infinite) :
  Irrational (series P) := by
  sorry

#well_defined_obligations erdos_269.variants.infinite
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  -- sorry: `P ≠ ∅`, so the `P`-smooth numbers (powers of `p ∈ P`) are infinite, `a P n > 0`, the
  -- `lcm`s are positive and grow fast enough (`≥ ∏_{p ∈ P} p ^ ⌊log_p a⌋`) for convergence.
  all_goals sorry
  ] erdos_269.variants.infinite

end Erdos269
