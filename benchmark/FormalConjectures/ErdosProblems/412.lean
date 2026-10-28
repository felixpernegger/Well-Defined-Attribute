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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/412.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 412

*Reference:* [erdosproblems.com/412](https://www.erdosproblems.com/412)

Reviewed by @b-mehta on 2025-05-27
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/412.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open ArithmeticFunction.sigma

namespace Erdos412

/--
Let $σ_1(n)=σ(n)$, the sum of divisors function, and $σ_k(n) = σ(σ_{k-1}(n))$.
Is it true that, for every $m, n ≥ 2$, there exist some $i, j$ such that $σ_i(m) = σ_j(n)$?
-/
@[category research open, AMS 11]
theorem erdos_412 : answer(sorry) ↔ ∀ᵉ (m ≥ 2) (n ≥ 2), ∃ i j, (σ 1)^[i] m = (σ 1)^[j] n := by
  sorry

#well_defined_obligations erdos_412
attribute [well_defined by
  all_goals
    have hσ : ∀ x, 1 < x → x + 1 ≤ σ 1 x := fun x hx => by
      rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      have := Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
        (Nat.one_mem_properDivisors_iff_one_lt.2 hx)
      omega
    have key : ∀ x, 2 ≤ x → ∀ j, 2 ≤ (⇑(σ 1))^[j] x := fun x hx j => by
      induction j with
      | zero => simpa using hx
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        have := hσ _ ih
        omega
    intro k _
    refine ⟨by simp, ?_⟩
    simp only [WellDefined.rawIterate]
    first
      | (have := key m ‹m ≥ 2› k; omega)
      | (have := key n ‹n ≥ 2› k; omega)
  ] erdos_412

end Erdos412
