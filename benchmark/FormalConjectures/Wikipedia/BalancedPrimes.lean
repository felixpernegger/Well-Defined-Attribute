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

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/BalancedPrimes.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Balanced prime conjecture

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Balanced_prime)
- [OEIS A6562](https://oeis.org/A6562)
-/

/-! Mirrored from `FormalConjectures/Wikipedia/BalancedPrimes.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

namespace BalancedPrimes

/--
Let $p_k$ be the $k$-th prime number.
Are there infinitely many $n$ such that $(p_n + p_{n+2}) / 2$ is prime?
-/
@[category research open, AMS 11]
theorem balanced_primes :
    answer(sorry) ↔ {n : ℕ | Prime ((Nat.nth Prime n + Nat.nth Prime (n + 2)) / 2)}.Infinite := by
  sorry

-- junk, benign: `(p₀ + p₂) / 2 = 7 / 2` truncates to the prime `3` at `n = 0` (for `n ≥ 1` both
-- primes are odd); one extra element does not change whether the set is infinite.
#well_defined_obligations balanced_primes
attribute [well_defined] balanced_primes

/--
Let $p_k$ be the $k$-th prime number.
Are there infinitely many $n$ such that
$p_n = \dfrac{\sum_{i = 1} ^ k p_{n - i} + p_{n + i}}{2*k}$?
-/
@[category research open, AMS 11]
theorem balanced_primes_order :
    answer(sorry) ↔ ∀ k > 0, {n : ℕ | k ≤ n ∧ 2 * k * Nat.nth Prime n = ∑ i ∈ .Ioc 0 k,
      ((n - i).nth Prime + (n + i).nth Prime)}.Infinite := by
  sorry

#well_defined_obligations balanced_primes_order
attribute [well_defined by
  all_goals try wd_leaves
  all_goals
    intros
    repeat' first | (apply And.intro) | (fail_if_no_progress intros)
    all_goals first
      | (simp only [Finset.mem_Ioc] at *; omega)
      | (rw [Set.Infinite.encard_eq (by
            convert Nat.infinite_setOfPred_prime using 2; ext; exact Nat.prime_iff.symm)]
         exact ENat.natCast_lt_top _)
  ] balanced_primes_order

end BalancedPrimes
