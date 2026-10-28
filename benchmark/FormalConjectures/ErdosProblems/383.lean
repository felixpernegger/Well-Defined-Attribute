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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/383.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 383

*Reference:* [erdosproblems.com/383](https://www.erdosproblems.com/383)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/383.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos383

/--
Is it true that for every $k$ there are infinitely many primes $p$ such that the largest prime
divisor of
$$
  \prod_{i = 0}^k (p ^ 2 + i)
$$
is $p$?
-/
@[category research open, AMS 11]
theorem erdos_383 : answer(sorry) ↔
    ∀ k, {p : ℕ | p.Prime ∧ Nat.maxPrimeFac (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)) = p}.Infinite := by
  sorry

#well_defined_obligations erdos_383
attribute [well_defined by
  -- sorry: the product has the factor `p ^ 2 + 0 ≥ 4` and all factors are positive.
  sorry
  ] erdos_383

end Erdos383
