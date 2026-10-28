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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/252.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 252

*References:*
 - [erdosproblems.com/252](https://www.erdosproblems.com/252)
 - [ErSt71] Erdös, P., and E. G. Straus. "Some number theoretic results." Pacific J. Math 36 (1971):
    635-646.
 - [ErSt74] Erdős, Paul, and Ernst Straus. "On the irrationality of certain series." Pacific journal
    of mathematics 55.1 (1974): 85-92.
 - [ErKa54] P. Erdős, M. Kac, Amer. Math. Monthly 61 (1954), Problem 4518.
 - [ScPu06] Schlage-Puchta, J. C., The irrationality of a number theoretical series. Ramanujan J.
    (2006), 455-460.
 - [FLC07] Friedlander, J. B. and Luca, F. and Stoiciu, M., On the irrationality of a divisor
    function series. Integers (2007).
 - [Pr22] Pratt, K., The irrationality of a divisor function series of Erdős and Kac.
    arXiv:2209.11124 (2022).
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/252.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

-- ported: inlined from `FormalConjectures/Wikipedia/Schinzel.lean`, which the upstream file imports.

open Polynomial
namespace Schinzel

/--
**Schinzel conjecture (H hypothesis)**
If a finite set of polynomials $f_i$ satisfies both Schinzel and Bunyakovsky conditions,
there exist infinitely many natural numbers $n$ such that $f_i(n)$ are primes for all $i$.
-/
@[category research open, AMS 11]
theorem schinzel_conjecture (fs : Finset ℤ[X]) (hfs : ∀ f ∈ fs, BunyakovskyCondition f)
    (hfs' : SchinzelCondition fs) : Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime} := by
  sorry

end Schinzel

open scoped Nat ArithmeticFunction.sigma

namespace Erdos252


/-- The series `∑ σ k n / n!`. -/
-- junk, benign: `σ k 0 = 0` is junk, so the `n = 0` term is `0 / 0! = 0`, while the informal sum
-- starts at `n = 1` (old verdict of `erdos_252` and its variants).
-- port: dropped the dumped condition `Summable fun n ↦ σ k n / n!`, true for every `k`.
@[well_defined by
  all_goals try first
    | positivity
    -- sorry: the series converges for every `k` (`σ k n ≤ n ^ (k + 1)` against `n!`).
    | (show Summable _; sorry)]
noncomputable def erdos_252_sum (k : ℕ) : ℝ := ∑' n, σ k n / (n ! : ℝ)

/-- Erdős Problem 252: irrationality of the sum for a given $k$. -/
@[category research open, AMS 11]
theorem erdos_252 :
    answer(sorry) ↔ ∀ k ≥ 1, Irrational (erdos_252_sum k) := by
  sorry

-- junk, benign: `σ k 0 = 0` is junk, so the `n = 0` term is `0 / 0! = 0`, while the informal sum
-- starts at `n = 1`. The series converges (`σ k n ≤ n ^ (k + 1)` against `n!`).
#well_defined_obligations erdos_252
attribute [well_defined] erdos_252

/-- `∑ σ 0 n / n!` is irrational. This is proved in [ErSt71]. -/
@[category research solved, AMS 11]
theorem erdos_252.variants.k_eq_zero : Irrational (erdos_252_sum 0) := by
  sorry

-- junk, benign: as `erdos_252` (the junk `n = 0` term is `0`, the informal sum starts at `n = 1`).
#well_defined_obligations erdos_252.variants.k_eq_zero
attribute [well_defined] erdos_252.variants.k_eq_zero

/-- `∑ σ 1 n / n!` is irrational. This is proved in [ErSt74]. -/
@[category research solved, AMS 11]
theorem erdos_252.variants.k_eq_one : Irrational (erdos_252_sum 1) := by
  sorry

-- junk, benign: as `erdos_252` (the junk `n = 0` term is `0`, the informal sum starts at `n = 1`).
#well_defined_obligations erdos_252.variants.k_eq_one
attribute [well_defined] erdos_252.variants.k_eq_one


/-- `∑ σ 2 n / n!` is irrational. This is proved in [ErKa54]. -/
@[category research solved, AMS 11]
theorem erdos_252.variants.k_eq_two : Irrational (erdos_252_sum 2) := by
  sorry

-- junk, benign: as `erdos_252` (the junk `n = 0` term is `0`, the informal sum starts at `n = 1`).
#well_defined_obligations erdos_252.variants.k_eq_two
attribute [well_defined] erdos_252.variants.k_eq_two

/-- `∑ σ 3 n / n!` is irrational. This is proved in [ScPu06] and [FLC07]. -/
@[category research solved, AMS 11]
theorem erdos_252.variants.k_eq_three : Irrational (erdos_252_sum 3) := by
  sorry

-- junk, benign: as `erdos_252` (the junk `n = 0` term is `0`, the informal sum starts at `n = 1`).
#well_defined_obligations erdos_252.variants.k_eq_three
attribute [well_defined] erdos_252.variants.k_eq_three

/-- `∑ σ 4 n / n!` is irrational. This is proved in [Pr22]. -/
@[category research solved, AMS 11]
theorem erdos_252.variants.k_eq_four : Irrational (erdos_252_sum 4) := by
  sorry

-- junk, benign: as `erdos_252` (the junk `n = 0` term is `0`, the informal sum starts at `n = 1`).
#well_defined_obligations erdos_252.variants.k_eq_four
attribute [well_defined] erdos_252.variants.k_eq_four

/-- For a fixed `k ≥ 5`, is `∑ σ k n / n!` irrational?. -/
@[category research open, AMS 11]
theorem erdos_252.variants.k_ge_five :
    answer(sorry) ↔ ∀ k ≥ 5, Irrational (erdos_252_sum k) := by
  sorry

-- junk, benign: as `erdos_252` (the junk `n = 0` term is `0`, the informal sum starts at `n = 1`).
#well_defined_obligations erdos_252.variants.k_ge_five
attribute [well_defined] erdos_252.variants.k_ge_five

/-- If Schinzel's conjecture is true, then `∑ σ k n / n!` is irrational for all `k`. This is proved
in [ScPu06]. -/
@[category research solved, AMS 11]
theorem erdos_252.variants.schinzel (hs : ∀ (fs : Finset (Polynomial ℤ)),
    (∀ f ∈ fs, BunyakovskyCondition f) → SchinzelCondition fs →
    Infinite ↑{n | ∀ f ∈ fs, Prime (Polynomial.eval (↑n) f).natAbs}) :
    ∀ k, Irrational (erdos_252_sum k) := by
  sorry

-- junk, benign: the `n = 0` term `σ k 0 / 0!` is the junk `0`; the informal sum starts at `n = 1`.
-- Summability holds (`σ k n ≤ n ^ (k + 1)`).
#well_defined_obligations erdos_252.variants.schinzel
attribute [well_defined] erdos_252.variants.schinzel

/-- If the prime `k`-tuples conjecture is true, then `∑ σ k n / n!` is irrational. This is proved
in [FLC07]. -/
@[category research solved, AMS 11]
theorem erdos_252.variants.prime_tuples {k : ℕ} (hk : 4 ≤ k) (hp : ∀ (a : Fin k → ℕ+)
    (b : Fin k → ℕ) (hab : ∀ p, p.Prime → ∃ n, ¬ p ∣ ∏ i, (a i * n + b i)),
    Set.Infinite {n | ∀ i : Fin k, (a i * n + b i).Prime} ) :
    Irrational (erdos_252_sum k) := by
  sorry

-- junk, benign: as `erdos_252` (the junk `n = 0` term is `0`, the informal sum starts at `n = 1`).
#well_defined_obligations erdos_252.variants.prime_tuples
attribute [well_defined] erdos_252.variants.prime_tuples

end Erdos252
