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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/938.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 938

*Reference:* [erdosproblems.com/938](https://www.erdosproblems.com/938)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/938.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Nat

namespace Erdos938

/--
Let $A=\{n_1 < n_2 < \cdots\}$ be the sequence of powerful numbers (if $p\mid n$ then $p^2\mid n$).
Are there only finitely many three-term progressions of consecutive terms $n_k,n_{k+1},n_{k+2}$?
-/
@[category research open, AMS 11]
theorem erdos_938 : answer(sorry) ↔ {P : Finset ℕ | (P : Set ℕ).IsAPOfLength 3 ∧ ∃ k,
    P = {nth Powerful k, nth Powerful (k + 1), nth Powerful (k + 2)}}.Finite := by
  sorry

#well_defined_obligations erdos_938
attribute [well_defined by
  all_goals
    rw [Set.Infinite.encard_eq ?_]
    · exact ENat.coe_lt_top _
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m + 1) ^ 2)
      (fun a b h => by simpa using h) fun m p hp => ?_
    have hpm : p ∣ m + 1 := (Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow
      (Nat.dvd_of_mem_primeFactors hp)
    exact pow_dvd_pow_of_dvd hpm 2
  ] erdos_938

end Erdos938
