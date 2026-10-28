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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/38771.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false



/-!
# Smallest composite $c$ such that $\textrm{primorial}(n) + c$ is prime

*References:*
- [A038771](https://oeis.org/A038771)
-/

/-! Mirrored from `FormalConjectures/OEIS/38771.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

open Filter Topology Real



namespace OeisA38771

-- port: the nonemptiness half of `a_n_exists` (below), needed by the check of `a`, which now
-- happens at its definition.
/-- The set whose infimum is `a n` is nonempty, by Dirichlet's theorem (as in `a_n_exists`). -/
theorem a_set_nonempty (n : ℕ) : {c : ℕ | (c > 1 ∧ ¬ c.Prime) ∧
    ((∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) + c).Prime}.Nonempty := by
  set Q : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i with hQdef
  have hQ : 0 < Q := Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
  obtain ⟨q, hqQ, hq⟩ := Nat.exists_infinite_primes (Q + 1)
  have : NeZero q := ⟨hq.ne_zero⟩
  have hunit : IsUnit (Q : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact ((Nat.Prime.coprime_iff_not_dvd hq).2 (Nat.not_dvd_of_pos_of_lt hQ (by omega))).symm
  obtain ⟨p, hp, hpp, hpq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit (Q + q)
  have hdvd : q ∣ p - Q := by
    have h := (ZMod.natCast_eq_natCast_iff p Q q).1 hpq
    exact (Nat.modEq_iff_dvd' (by omega)).1 h.symm
  refine ⟨p - Q, ⟨by omega, Nat.not_prime_of_dvd_of_lt hdvd hq.two_le (by omega)⟩, ?_⟩
  rwa [Nat.add_sub_cancel' (by omega : Q ≤ p)]

/-- $a(n)$ is the smallest composite number $c$ such that $\textrm{primorial}(n) + c$ is prime. -/
-- The set is nonempty by `a_set_nonempty` (`sInf ∅ = 0`), and there are infinitely many primes.
@[well_defined by
  all_goals try first
    | (intro x _
       rw [Set.Infinite.encard_eq Nat.infinite_setOfPred_prime]
       exact ENat.natCast_lt_top _)
    | exact a_set_nonempty n
    | exact OrderBot.bddBelow _]
noncomputable def a (n : ℕ) : ℕ :=
  let Qn : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i
  let is_composite (c : ℕ) : Prop := c > 1 ∧ ¬ c.Prime
  sInf { c : ℕ | is_composite c ∧ (Qn + c).Prime }

@[category test, AMS 11]
theorem a_0 : a 0 = 4 := by
  change sInf { c : ℕ | (c > 1 ∧ ¬ c.Prime) ∧
    ((∏ i ∈ Finset.range 0, Nat.nth Nat.Prime i) + c).Prime } = 4
  have hQ : (∏ i ∈ Finset.range 0, Nat.nth Nat.Prime i) = 1 := by rfl
  rw [hQ]
  have h_least : IsLeast { c : ℕ | (c > 1 ∧ ¬ c.Prime) ∧ (1 + c).Prime } 4 := by
    refine ⟨⟨⟨by decide, by decide⟩, by decide⟩, ?_⟩
    intro c hc
    by_contra! hlt
    interval_cases c <;> revert hc <;> decide
  exact h_least.csInf_eq

@[category test, AMS 11]
theorem a_1 : a 1 = 9 := by
  change sInf { c : ℕ | (c > 1 ∧ ¬ c.Prime) ∧
    ((∏ i ∈ Finset.range 1, Nat.nth Nat.Prime i) + c).Prime } = 9
  have hQ : (∏ i ∈ Finset.range 1, Nat.nth Nat.Prime i) = 2 := by
    rw [Finset.prod_range_one, Nat.nth_prime_zero_eq_two]
  rw [hQ]
  have h_least : IsLeast { c : ℕ | (c > 1 ∧ ¬ c.Prime) ∧ (2 + c).Prime } 9 := by
    refine ⟨⟨⟨by decide, by decide⟩, by decide⟩, ?_⟩
    intro c hc
    by_contra! hlt
    interval_cases c <;> revert hc <;> decide
  exact h_least.csInf_eq

@[category test, AMS 11]
theorem a_2 : a 2 = 25 := by
  change sInf { c : ℕ | (c > 1 ∧ ¬ c.Prime) ∧
    ((∏ i ∈ Finset.range 2, Nat.nth Nat.Prime i) + c).Prime } = 25
  have hQ : (∏ i ∈ Finset.range 2, Nat.nth Nat.Prime i) = 6 := by
    rw [Finset.prod_range_succ, Finset.prod_range_one,
      Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    rfl
  rw [hQ]
  have h_least : IsLeast { c : ℕ | (c > 1 ∧ ¬ c.Prime) ∧ (6 + c).Prime } 25 := by
    refine ⟨⟨⟨by decide, by decide⟩, by decide⟩, ?_⟩
    intro c hc
    by_contra! hlt
    interval_cases c <;> revert hc <;> decide
  exact h_least.csInf_eq

@[category test, AMS 11]
theorem a_3 : a 3 = 49 := by
  change sInf { c : ℕ | (c > 1 ∧ ¬ c.Prime) ∧
    ((∏ i ∈ Finset.range 3, Nat.nth Nat.Prime i) + c).Prime } = 49
  have hQ : (∏ i ∈ Finset.range 3, Nat.nth Nat.Prime i) = 30 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one,
      Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
    rfl
  rw [hQ]
  have h_least : IsLeast { c : ℕ | (c > 1 ∧ ¬ c.Prime) ∧ (30 + c).Prime } 49 := by
    refine ⟨⟨⟨by decide, by decide⟩, by decide⟩, ?_⟩
    intro c hc
    by_contra! hlt
    interval_cases c <;> revert hc <;> decide
  exact h_least.csInf_eq

/--
$a(n) \ne 0$ for all $n$ (i.e., a suitable composite $c$ always exists).
The following more general statement follows from Dirichlet's theorem
on primes in arithmetic progressions:
  there doesn't exist a > 0 natural number such that p - a is prime for every prime p > a.

Choose q prime such that q is coprime with a, and p > a + q prime such that q | p - a
(such a p exists from Dirichlet's theorem). Then p - a is composite, a contradiction.
-/
@[category textbook, AMS 11]
theorem a_n_exists (n : ℕ) : a n ≠ 0 := by
  unfold a
  set Q : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i with hQdef
  have hQ : 0 < Q := Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
  -- A prime `q > Q` is coprime to `Q`.
  obtain ⟨q, hqQ, hq⟩ := Nat.exists_infinite_primes (Q + 1)
  have : NeZero q := ⟨hq.ne_zero⟩
  have hunit : IsUnit (Q : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact ((Nat.Prime.coprime_iff_not_dvd hq).2 (Nat.not_dvd_of_pos_of_lt hQ (by omega))).symm
  -- By Dirichlet there is a prime `p > Q + q` with `p ≡ Q (mod q)`; then `c = p - Q` is composite.
  obtain ⟨p, hp, hpp, hpq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit (Q + q)
  have hdvd : q ∣ p - Q := by
    have h := (ZMod.natCast_eq_natCast_iff p Q q).1 hpq
    exact (Nat.modEq_iff_dvd' (by omega)).1 h.symm
  have hmem : p - Q ∈ {c : ℕ | (c > 1 ∧ ¬ c.Prime) ∧ (Q + c).Prime} := by
    refine ⟨⟨by omega, Nat.not_prime_of_dvd_of_lt hdvd hq.two_le (by omega)⟩, ?_⟩
    rwa [Nat.add_sub_cancel' (by omega : Q ≤ p)]
  have := Nat.sInf_mem ⟨_, hmem⟩
  exact fun h0 => by rw [h0] at this; exact absurd this.1.1 (by norm_num)

#well_defined_obligations a_n_exists
attribute [well_defined] a_n_exists

/--
Conjecture:
$\liminf_{n \to \infty} \frac{a(n)}{p_{n+1}^2} = 1 <$
$\limsup_{n \to \infty} \frac{a(n)}{p_{n+1}^2} = 2$.
- Charles R Greathouse IV and Thomas Ordowski, Apr 24 2015
-/
@[category research open, AMS 11]
theorem conjecture1 :
    let p_next_sq (n : ℕ) : ℝ := ((Nat.nth Nat.Prime n : ℝ)) ^ 2
    let seq (n : ℕ) : ℝ := (a n : ℝ) / p_next_sq n
    (liminf seq atTop = 1) ∧ (limsup seq atTop = 2) := by
  sorry

-- junk, self-refuting: `a n ≥ p_n ^ 2`, but no upper bound of `a n / p_n ^ 2` is known; if the ratio
-- were unbounded, `limsup` (and, if it tends to `∞`, `liminf`) would be the junk `0` in `ℝ`, which
-- falsifies `limsup … = 2` (`liminf … = 1`) as the intended `∞` does.
#well_defined_obligations conjecture1
attribute [well_defined by
  all_goals try wd_eventually
  wd_pointwise
  all_goals try first
    | wd_erdos
    | (dsimp only
       show _ ≠ 0
       exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_nth_prime _).ne_zero))
    | (apply Filter.isBoundedUnder_of
       refine ⟨0, fun n => ?_⟩
       dsimp only
       positivity)
    | (apply Filter.isCoboundedUnder_le_of_le atTop (x := (0 : ℝ))
       intro n
       dsimp only
       positivity)
  ] conjecture1

/--
All the terms in this sequence have exactly two prime factors.
This conjecture is true for the first 133 terms.
- [Dmitry Kamenetsky](https://oeis.org/wiki/User:Dmitry_Kamenetsky), Jan 06 2019
-/
@[category research open, AMS 11]
theorem conjecture2 (n : ℕ) : (a n).IsSemiprime := by
  sorry

#well_defined_obligations conjecture2
attribute [well_defined] conjecture2

end OeisA38771
