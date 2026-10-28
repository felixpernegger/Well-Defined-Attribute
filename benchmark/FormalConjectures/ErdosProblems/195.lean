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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/195.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 195

*References:*
- [erdosproblems.com/195](https://www.erdosproblems.com/195)
- [Ad22] Adenwalla, S., Avoiding Monotone Arithmetic Progressions in Permutations of Integers.
  arXiv:2211.04451 (2022).
- [Ge19] Geneson, Jesse, Forbidden arithmetic progressions in permutations of subsets of the
  integers. Discrete Math. (2019), 1489-1491.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/195.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos195

/--
What is the largest $k$ such that in any permutation of $\mathbb{Z}$ there must exist a
monotone $k$-term arithmetic progression $x_1 < \cdots < x_k$?

Here a permutation of $\mathbb{Z}$ is a one-sided arrangement $a_1, a_2, a_3, \ldots$ of the
integers, i.e. a bijection $\mathbb{N} \to \mathbb{Z}$, and a monotone $k$-term arithmetic
progression is a subsequence $a_{i_1}, \ldots, a_{i_k}$ with $i_1 < \cdots < i_k$ forming an
increasing or decreasing arithmetic progression.
-/
@[category research open, AMS 5]
theorem erdos_195 :
    answer(sorry) = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  sorry

-- junk, benign: `answer(sorry) = sSup S` with the intended answer pins down a bounded,
-- nonempty `S` (as known); the junk value `0` is not the intended answer.
#well_defined_obligations erdos_195
attribute [well_defined] erdos_195

/--
Geneson [Ge19] proved that k ≤ 5.
-/
@[category research solved, AMS 5]
theorem erdos_195.variants.leq_5_bound :
    5 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  sorry

-- JUNK, weaker than intended: `sSup S = 0` for an unbounded `S ⊆ ℕ`, so `5 ≥ sSup S` holds
-- whether or not `S` is bounded; the informal bound also says that `S` is bounded (true, so the
-- statement keeps its truth value).
#well_defined_obligations erdos_195.variants.leq_5_bound
attribute [well_defined] erdos_195.variants.leq_5_bound

/--
Adenwalla [Ad22] proved that k ≤ 4.
-/
@[category research solved, AMS 5]
theorem erdos_195.variants.leq_4_bound :
    4 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  sorry

-- JUNK, weaker than intended: as `leq_5_bound`, `4 ≥ sSup S` also holds for unbounded `S`.
#well_defined_obligations erdos_195.variants.leq_4_bound
attribute [well_defined] erdos_195.variants.leq_4_bound

end Erdos195
