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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/893.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 893

*References:*
- [erdosproblems.com/893](https://www.erdosproblems.com/893)
- [KoLu25] V. Kovač and F. Luca, On the number of divisors of Mersenne numbers. arXiv:2506.04883 (2025).
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/893.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter Finset
open scoped ArithmeticFunction.sigma

namespace Erdos893

/--
Definition of function $f(n) := \sum_{1\leq k\leq n}\tau(2^k-1)$.
Here $\tau$ is the divisor counting function, which is `σ 0` in mathlib.
-/
@[well_defined if [∀ x ∈ Icc (1 : ℕ) n, (1 : ℕ) ≤ (2 : ℕ) ^ x → (1 : ℕ) ≤ (2 : ℕ) ^ x,
    ∀ x ∈ Icc (1 : ℕ) n, (1 : ℕ) ≤ (2 : ℕ) ^ x ∧ (2 : ℕ) ^ x - (1 : ℕ) ≠ (0 : ℕ)]
  by all_goals try wd_conds]
def f (n : ℕ) : ℕ :=  ∑ k ∈ Finset.Icc 1 n, σ 0 (2^k - 1)

/--
Does the limit $\lim_{n\to\infty} \frac{f(2n)}{f(n)}$ tend to infinity?

(Other finite limits have been ruled out by [KoLu25], see below)
-/
@[category research open, AMS 5]
theorem erdos_893 :
    answer(sorry) ↔ Tendsto (fun n : ℕ => (f (2 * n) : ℝ) / (f n : ℝ)) atTop atTop := by
  sorry

-- junk, benign: `f 0 = 0` only at `n = 0`, irrelevant for the limit.
#well_defined_obligations erdos_893
attribute [well_defined by all_goals try wd_eventually] erdos_893


/--
Kovač and Luca [KoLu25] (building on a heuristic independently found by
Cambie (personal communication)) have shown that there is no finite limit, in that
$\lim_{n\to\infty} \frac{f(2n)}{f(n)}$ is unbounded.
-/
@[category research solved, AMS 5]
theorem erdos_893.variants.unbounded :
   ¬ BddAbove (Set.range fun n : ℕ => (f (2 * n) : ℝ) / f n) := by
  sorry

-- junk, benign: `f 0 = 0` makes the `n = 0` ratio junk `0`, which does not change unboundedness;
-- `f n ≥ 1` for `n ≥ 1`.
#well_defined_obligations erdos_893.variants.unbounded
attribute [well_defined] erdos_893.variants.unbounded


end Erdos893
