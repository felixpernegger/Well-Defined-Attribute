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

-- port: ported from `Archive/benchmark/FormalConjectures/GreensOpenProblems/64.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Green's Open Problem 64

*Reference:* [Ben Green's Open Problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.64)

Do there exist infinitely many primes $p$ for which $p - 2$ has an odd number of prime factors,
counted with multiplicity?
-/

/-! Mirrored from `FormalConjectures/GreensOpenProblems/64.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/GreensOpenProblems/RESULTS.md` for the triage. -/

open ArithmeticFunction

open scoped ArithmeticFunction.Omega

namespace Green64

/--
Do there exist infinitely many primes $p$ for which $p - 2$ has an odd number of prime factors,
counted with multiplicity (i.e. $\Omega(p - 2)$ is odd)?
-/
@[category research open, AMS 11]
theorem green_64 :
    answer(sorry) ↔ {p : ℕ | p.Prime ∧ Odd (Ω (p - 2))}.Infinite := by
  sorry

-- junk, benign: `Ω (p - 2)` at `p = 2` is `Ω 0 = 0` (even), so `2` is not in the set; one prime
-- more or less does not change whether the set is infinite. (`2 ≤ p` holds for primes.)
#well_defined_obligations green_64
attribute [well_defined] green_64

/-- $5$ satisfies the condition: $5$ is prime and $5 - 2 = 3$ is prime, so $\Omega(3) = 1$ is odd. -/
@[category test, AMS 11]
theorem green_64_mem_five : 5 ∈ {p : ℕ | p.Prime ∧ Odd (Ω (p - 2))} := by
  refine ⟨by norm_num, ?_⟩
  rw [show (5 : ℕ) - 2 = 3 by norm_num, cardFactors_apply_prime (by norm_num)]
  exact odd_one

/-- $7$ satisfies the condition: $7$ is prime and $7 - 2 = 5$ is prime, so $\Omega(5) = 1$ is odd. -/
@[category test, AMS 11]
theorem green_64_mem_seven : 7 ∈ {p : ℕ | p.Prime ∧ Odd (Ω (p - 2))} := by
  refine ⟨by norm_num, ?_⟩
  rw [show (7 : ℕ) - 2 = 5 by norm_num, cardFactors_apply_prime (by norm_num)]
  exact odd_one

/-- $11$ does *not* satisfy the condition: although $11$ is prime, $11 - 2 = 9 = 3 ^ 2$ has
$\Omega(9) = 2$ prime factors, which is even. This shows the condition is non-trivial. -/
@[category test, AMS 11]
theorem green_64_not_mem_eleven : 11 ∉ {p : ℕ | p.Prime ∧ Odd (Ω (p - 2))} := by
  rintro ⟨-, hodd⟩
  rw [show (11 : ℕ) - 2 = 3 ^ 2 by norm_num, cardFactors_apply_prime_pow (by norm_num)] at hodd
  exact (by decide : ¬ Odd 2) hodd

/--
The same question as `green_64` but with $p - 1$ instead of $p - 2$.
Green notes this is "probably more natural".
-/
@[category research open, AMS 11]
theorem green_64.variants.p_sub_one :
    answer(sorry) ↔ {p : ℕ | p.Prime ∧ Odd (Ω (p - 1))}.Infinite := by
  sorry

#well_defined_obligations green_64.variants.p_sub_one
attribute [well_defined by
  all_goals (have := ‹Nat.Prime _›.two_le; omega)
  ] green_64.variants.p_sub_one

end Green64
