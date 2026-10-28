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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/267.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 267

*Reference:* [erdosproblems.com/267](https://www.erdosproblems.com/267)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/267.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos267

/--
Let $F_1=F_2=1$ and $F_{n+1} = F_n + F_{n-1}$ be the Fibonacci sequence.
Let $n_1 < n_2 < \dots$ be an infinite sequence with $\frac{n_{k+1}}{n_k} \ge c > 1$. Must
$\sum_k \frac 1 {F_{n_k}}$ be irrational?
-/
@[category research solved, AMS 11, formal_proof using lean4 at "https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-267/Research/Basic.lean"]
theorem erdos_267 : answer(True) ↔ ∀ᵉ (n : ℕ → ℕ) (c > (1 : ℚ)), StrictMono n → (∀ k, c ≤ n (k+1) / n k) →
    Irrational (∑' k, 1 / (Nat.fib <| n k)) := by
  sorry

-- junk, self-refuting: `n 0 = 0` makes `c ≤ n 1 / n 0 = 0` false for `c > 1`, so the junk
-- sequences are excluded and then `n k ≥ 1`, `fib (n k) ≠ 0`, and the sum converges.
#well_defined_obligations erdos_267
attribute [well_defined by
  -- sorry: `n 0 ≠ 0` by the ratio hypothesis at `k = 0`, then `n k ≥ 1`, `fib (n k) ≥ 1` and the
  -- terms decay geometrically (`n` strictly increasing, `fib` exponential).
  all_goals sorry
  ] erdos_267

/--
Let $F_1=F_2=1$ and $F_{n+1} = F_n + F_{n-1}$ be the Fibonacci sequence.
Let $n_1 < n_2 < \dots$ be an infinite sequence with $\frac {n_k}{k} \to \infty$. Must
$\sum_k \frac 1 {F_{n_k}}$ be irrational?
-/
@[category research open, AMS 11]
theorem erdos_267.variants.generalisation_ratio_limit_to_infinity : answer(sorry) ↔ ∀ (n : ℕ → ℕ),
    StrictMono n → Filter.Tendsto (fun k => (n (k+1) / k.succ : ℝ)) Filter.atTop Filter.atTop →
    Irrational (∑' k, 1 / (Nat.fib <| n k)) := by
  sorry

-- junk, benign: if `n 0 = 0`, the first term `1 / fib 0` is the junk `0` (the informal sequence is
-- positive); the other terms are meaningful and summable.
#well_defined_obligations erdos_267.variants.generalisation_ratio_limit_to_infinity
attribute [well_defined by
  all_goals try wd_eventually
  ] erdos_267.variants.generalisation_ratio_limit_to_infinity

/--
Good [Go74] and Bicknell and Hoggatt [BiHo76] have shown that $\sum_n \frac 1 {F_{2^n}}$ is irrational.


Formal proof provided by AlphaProof
Ref:
* [Go74] Good, I. J., _A reciprocal series of Fibonacci numbers_
* [BiHo76] Hoggatt, Jr., V. E. and Bicknell, Marjorie, _A reciprocal series of Fibonacci numbers with subscripts $2\sp{n}k$_
-/
@[category research solved, AMS 11, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/2663234a28260853790aa5752d8d4550ff0ab1ca/FormalConjectures/ErdosProblems/267.lean#L56"]
theorem erdos_267.variants.specialization_pow_two :
    Irrational <| ∑' k, 1 / (Nat.fib <| 2^k) := by
  sorry

#well_defined_obligations erdos_267.variants.specialization_pow_two
attribute [well_defined by
  all_goals try wd_arith
  -- sorry: `fib (2 ^ k) ≥ 2 ^ (k - 1)`, so the terms decay geometrically.
  sorry
  ] erdos_267.variants.specialization_pow_two

/--
The sum $\sum_n \frac 1 {F_{n}}$ itself was proved to be irrational by André-Jeannin.

Ref: André-Jeannin, Richard, _Irrationalité de la somme des inverses de certaines suites récurrentes_.
-/
@[category research solved, AMS 11]
theorem erdos_267.variants.fibonacci_inverse_sum :
    Irrational <| ∑' k, 1 / (Nat.fib k) := by
  sorry

-- junk, benign: the `k = 0` term `1 / fib 0 = 1 / 0` is the junk `0`, as the informal sum starts at
-- `k = 1`. Summability holds (`fib` grows exponentially).
#well_defined_obligations erdos_267.variants.fibonacci_inverse_sum
attribute [well_defined] erdos_267.variants.fibonacci_inverse_sum

end Erdos267
