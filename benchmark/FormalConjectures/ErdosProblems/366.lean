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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/366.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 366

*Reference:* [erdosproblems.com/366](https://www.erdosproblems.com/366)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/366.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos366

/--
Are there any $2$-full $n$ such that $n+1$ is $3$-full?
-/
@[category research open, AMS 11]
theorem erdos_366 : answer(sorry) ↔ ∃ n > 0, (2).Full n ∧ (3).Full (n + 1) := by
  sorry

#well_defined_obligations erdos_366
attribute [well_defined] erdos_366

/--
Note that $8$ is $3$-full and $9$ is 2-full.
-/
@[category test, AMS 11]
theorem exists_three_full_then_two_full : ∃ n > 0, (3).Full n ∧ (2).Full (n + 1) := by
  use 8
  norm_num +contextual [Nat.Full, Nat.primeFactors, Nat.primeFactorsList]

/--
Erdős and Graham asked whether $(8, 9)$ is the only pair of consecutive integers $n$, $n+1$
with $n$ $3$-full and $n+1$ $2$-full. The answer is no: $12167 = 23^3$ and
$12168 = 2^3 3^2 13^2$ is another such pair, already known to Golomb [Go70].
-/
@[category research solved, AMS 11]
theorem erdos_366.variants.three_two :
    answer(False) ↔ ∀ n > 0, (3).Full n ∧ (2).Full (n + 1) → n = 8 := by
  refine ⟨False.elim, fun h ↦ absurd (h 12167 (by norm_num) ?_) (by norm_num)⟩
  norm_num +contextual [Nat.Full, Nat.primeFactors, Nat.primeFactorsList]

#well_defined_obligations erdos_366.variants.three_two
attribute [well_defined] erdos_366.variants.three_two

/--
Are there any consecutive pairs of $3$-full integers?
-/
@[category research open, AMS 11]
theorem erdos_366.variants.weaker : answer(sorry) ↔
    ∃ n > 0, (3).Full n ∧ (3).Full (n + 1) := by
  sorry

#well_defined_obligations erdos_366.variants.weaker
attribute [well_defined] erdos_366.variants.weaker


end Erdos366
