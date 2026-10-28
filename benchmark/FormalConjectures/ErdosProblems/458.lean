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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/458.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 458
*Reference:* [erdosproblems.com/458](https://www.erdosproblems.com/458)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/458.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos458

/--
The least common multiple of the integers in the set $\{1, \dots, n\}$.
-/
@[well_defined]
def lcm_upto (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm id

/--
Let $\operatorname{lcm}(1, \dots, n)$ denote the least common multiple of $\{1, \dots, n\}$.
Let $p_k$ be the $k$-th prime.
Is it true that for all $k \geq 1$, $\operatorname{lcm}(1, \dots, p_{k+1}-1) < p_k \cdot \operatorname{lcm}(1, \dots, p_k)$?
-/
@[category research open, AMS 11]
theorem erdos_458 :
    answer(sorry) ↔ ∀ k : ℕ, lcm_upto ((k + 1).nth Prime - 1)
     < k.nth Prime * lcm_upto (k.nth Prime) := by
    sorry

#well_defined_obligations erdos_458
attribute [well_defined by
  -- sorry: `Prime` here is `_root_.Prime`, which on `ℕ` is `Nat.Prime` (`Nat.prime_iff`): the set is
  -- infinite (`encard = ⊤`) and `nth Prime (k + 1) ≥ 2`.
  all_goals sorry
  ] erdos_458

end Erdos458
