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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/409.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 409

*Reference:* [erdosproblems.com/409](https://www.erdosproblems.com/409)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/409.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open scoped Topology ArithmeticFunction.sigma Nat
open Filter

namespace Erdos409

/--
How many iterations of $n\mapsto\phi(n) + 1$ are needed before a prime is reached?
-/
-- Formalisation note: the sequence of iterates always terminates if `n > 0`
-- since it is strictly decreasing unless the input is prime, at which point
-- it becomes static. See also https://oeis.org/A39651
@[category research open, AMS 11]
theorem erdos_409.parts.i (n : ℕ) (hn : 0 < n) :
    IsLeast { i | (φ · + 1)^[i] n |>.Prime } answer(sorry) := by
  sorry

#well_defined_obligations erdos_409.parts.i
attribute [well_defined] erdos_409.parts.i

/-- If $n > 0$, then the iteration $n\mapsto\phi(n) + 1$ necessarily
reaches a prime. -/
@[category test, AMS 11]
theorem erdos_409.variants.termination (n : ℕ) (hn : 0 < n) :
    ∃ i, (φ · + 1)^[i] n |>.Prime := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hp : n.Prime
    · exact ⟨0, by simpa using hp⟩
    · have h1 : n = 1 ∨ 1 < n := by omega
      rcases h1 with h1 | h1
      · subst h1
        refine ⟨1, ?_⟩
        norm_num [Function.iterate_one, Nat.totient_one]
      · have hlt : φ n < n := Nat.totient_lt n h1
        have hne : φ n ≠ n - 1 := by
          intro h
          exact hp ((Nat.totient_eq_iff_prime hn).1 h)
        have hdec : φ n + 1 < n := by omega
        have hpos : 0 < φ n + 1 := by positivity
        obtain ⟨i, hi⟩ := ih (φ n + 1) hdec hpos
        refine ⟨i + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        exact hi

-- Formalisation note: it's possible that solution to `erdos_409.parts.i` needs to be
-- expressed asymptotically. To handle this we include `IsTheta`, `IsBigO`
-- and `IsLittleO` variants below. Since a solution is not known this necessitates
-- the use of an `answer(sorry)` placeholder. Trivial or sub-optimal solutions
-- will therefore exist to the asymptotic formalisations. A true solution to
-- the asymptotic variants should have a degree of optimality or non-triviality to it.
/--
Let $c(n)$ be the minimum number of iterations of $n\mapsto\phi(n) + 1$ before a prime
is reached. What is $\Theta(c(n))$?
-/
@[category research open, AMS 11]
theorem erdos_409.parts.i.isTheta (c : ℕ → ℕ)
    (h : ∀ n > 0, IsLeast { i | (φ · + 1)^[i] n |>.Prime } (c n)) :
    (fun n => (c n : ℝ)) =Θ[atTop] (answer(sorry) : ℕ → ℝ) := by
  sorry

#well_defined_obligations erdos_409.parts.i.isTheta
attribute [well_defined] erdos_409.parts.i.isTheta

/--
Let $c(n)$ be the minimum number of iterations of $n\mapsto\phi(n) + 1$ before a prime
is reached. Find the simplest function $g(n)$ such that $c(n) = O(g(n))$?
-/
@[category research open, AMS 11]
theorem erdos_409.parts.i.isBigO (c : ℕ → ℕ)
    (h : ∀ n > 0, IsLeast { i | (φ · + 1)^[i] n |>.Prime } (c n)) :
    (fun n => (c n : ℝ)) =O[atTop] (answer(sorry) : ℕ → ℝ) := by
  sorry

#well_defined_obligations erdos_409.parts.i.isBigO
attribute [well_defined] erdos_409.parts.i.isBigO

/--
Let $c(n)$ be the minimum number of iterations of $n\mapsto\phi(n) + 1$ before a prime
is reached. Find the simplest function $g(n)$ such that $c(n) = o(g(n))$?
-/
@[category research open, AMS 11]
theorem erdos_409.parts.i.isLittleO (c : ℕ → ℕ)
    (h : ∀ n > 0, IsLeast { i | (φ · + 1)^[i] n |>.Prime } (c n)) :
    (fun n => (c n : ℝ)) =o[atTop] (answer(sorry) : ℕ → ℝ) := by
  sorry

#well_defined_obligations erdos_409.parts.i.isLittleO
attribute [well_defined] erdos_409.parts.i.isLittleO

/--
Can infinitely many $n$ reach the same prime under the iteration $n\mapsto\phi(n) + 1$?
-/
@[category research open, AMS 11]
theorem erdos_409.parts.ii :
    answer(sorry) ↔ ∃ (p : ℕ) (hp : p.Prime), { n | ∃ i, (φ · + 1)^[i] n = p }.Infinite := by
  sorry

#well_defined_obligations erdos_409.parts.ii
attribute [well_defined] erdos_409.parts.ii

/--
What is the density of $n$ which reach any fixed prime under the iteration $n\mapsto\phi(n) + 1$?
-/
@[category research open, AMS 11]
theorem erdos_409.parts.iii (p : ℕ) (h : p.Prime) :
    { n | ∃ i, (φ · + 1)^[i] n = p }.HasDensity answer(sorry) := by
  sorry

#well_defined_obligations erdos_409.parts.iii
attribute [well_defined] erdos_409.parts.iii

/--
If the iteration $n\mapsto\sigma(n) - 1$ starting at $n > 1$ reaches a prime, how many
iterations are needed before a prime is reached?
-/
-- Formalisation note: termination of this sequence is not known in general since
-- it is strictly increasing except at primes, so it is assumed as a hypothesis.
@[category research open, AMS 11]
theorem erdos_409.variants.sigma (n : ℕ) (hn : n > 1)
    (hterm : ∃ i, (σ 1 · - 1)^[i] n |>.Prime) :
    IsLeast { i | (σ 1 · - 1)^[i] n |>.Prime } answer(sorry) := by
  sorry

#well_defined_obligations erdos_409.variants.sigma
attribute [well_defined by
  all_goals
    have hσ : ∀ x, 1 < x → x + 1 ≤ σ 1 x := fun x hx => by
      rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      have := Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
        (Nat.one_mem_properDivisors_iff_one_lt.2 hx)
      omega
    have key : ∀ j, 1 < (fun x => σ 1 x - 1)^[j] n := fun j => by
      induction j with
      | zero => simpa using ‹n > 1›
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        have := hσ _ ih
        omega
    intro j _
    have h1 := key j
    have h2 := hσ _ h1
    refine ⟨by simp, ?_, ?_⟩ <;> simp only [WellDefined.rawIterate] <;> omega
  ] erdos_409.variants.sigma

/-- If $n > 1$ then the iteration $n\mapsto\sigma(n) - 1$ necessarily reaches a prime.
Note: this is open — it is not clear that the σ iteration always terminates,
since it is non-decreasing (unlike the φ iteration which is strictly decreasing). -/
@[category research open, AMS 11]
theorem erdos_409.variants.sigma_termination (n : ℕ) (hn : n > 1) :
    ∃ i, (σ 1 · - 1)^[i] n |>.Prime := by
  sorry

#well_defined_obligations erdos_409.variants.sigma_termination
attribute [well_defined by
  all_goals
    have hσ : ∀ x, 1 < x → x + 1 ≤ σ 1 x := fun x hx => by
      rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      have := Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
        (Nat.one_mem_properDivisors_iff_one_lt.2 hx)
      omega
    have key : ∀ j, 1 < (fun x => σ 1 x - 1)^[j] n := fun j => by
      induction j with
      | zero => simpa using ‹n > 1›
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        have := hσ _ ih
        omega
    intro j _
    have h1 := key j
    have h2 := hσ _ h1
    refine ⟨by simp, ?_, ?_⟩ <;> simp only [WellDefined.rawIterate] <;> omega
  ] erdos_409.variants.sigma_termination

-- Formalisation note: See the above formalisation note for the rationale
-- for including asymptotic variants
/--
Let $c(n)$ be the minimum number of iterations of $n\mapsto\sigma(n) - 1$ before a prime
is reached. What is $\Theta(c(n))$?
-/
@[category research open, AMS 11]
theorem erdos_409.variants.sigma_isTheta (c : ℕ → ℕ)
    (h : ∀ n > 1, IsLeast { i | (σ 1 · - 1)^[i] n |>.Prime } (c n)) :
    (fun n => (c n : ℝ)) =Θ[atTop] (answer(sorry) : ℕ → ℝ) := by
  sorry

#well_defined_obligations erdos_409.variants.sigma_isTheta
attribute [well_defined] erdos_409.variants.sigma_isTheta

/--
Let $c(n)$ be the minimum number of iterations of $n\mapsto\sigma(n) - 1$ before a prime
is reached. Find the simplest function $g(n)$ such that $c(n) = O(g(n))$?
-/
@[category research open, AMS 11]
theorem erdos_409.variants.sigma_isBigO (c : ℕ → ℕ)
    (h : ∀ n > 1, IsLeast { i | (σ 1 · - 1)^[i] n |>.Prime } (c n)) :
    (fun n => (c n : ℝ)) =O[atTop] (answer(sorry) : ℕ → ℝ) := by
  sorry

#well_defined_obligations erdos_409.variants.sigma_isBigO
attribute [well_defined] erdos_409.variants.sigma_isBigO

/--
Let $c(n)$ be the minimum number of iterations of $n\mapsto\sigma(n) - 1$ before a prime
is reached. Find the simplest function $g(n)$ such that $c(n) = o(g(n))$?
-/
@[category research open, AMS 11]
theorem erdos_409.variants.sigma_isLittleO (c : ℕ → ℕ)
    (h : ∀ n > 1, IsLeast { i | (σ 1 · - 1)^[i] n |>.Prime } (c n)) :
    (fun n => (c n : ℝ)) =o[atTop] (answer(sorry) : ℕ → ℝ) := by
  sorry

#well_defined_obligations erdos_409.variants.sigma_isLittleO
attribute [well_defined] erdos_409.variants.sigma_isLittleO

/--
Is it true that iterates of $n\mapsto\sigma(n) - 1$ always reach a prime?
-/
@[category research open, AMS 11]
theorem erdos_409.variants.sigma_prime_termination :
    answer(sorry) ↔ ∀ n > 1, ∃ i, (σ 1 · - 1)^[i] n |>.Prime := by
  sorry

#well_defined_obligations erdos_409.variants.sigma_prime_termination
attribute [well_defined by
  all_goals try wd_eventually
  wd_pointwise
  all_goals
    have hσ : ∀ x, 1 < x → x + 1 ≤ σ 1 x := fun x hx => by
      rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      have := Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
        (Nat.one_mem_properDivisors_iff_one_lt.2 hx)
      omega
    have key : ∀ j, 1 < (fun x => σ 1 x - 1)^[j] n := fun j => by
      induction j with
      | zero => simpa using ‹n > 1›
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        have := hσ _ ih
        omega
    intro j _
    have h1 := key j
    have h2 := hσ _ h1
    refine ⟨by simp, ?_, ?_⟩ <;> simp only [WellDefined.rawIterate] <;> omega
  ] erdos_409.variants.sigma_prime_termination

end Erdos409
