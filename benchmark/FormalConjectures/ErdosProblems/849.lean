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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/849.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 849

*Reference:* [erdosproblems.com/849](https://www.erdosproblems.com/849)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/849.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Nat

namespace Erdos849

/--
Is it true that, for every integer $t\geq1$, there is some integer $a$ such that ${n \choose k} = a$
with $1\leq k \le \frac{n}{2}$ has exactly $t$ solutions?
-/
@[category research open, AMS 11]
theorem erdos_849 : answer(sorry) ↔
    ∀ t ≥ 1, ∃ a : ℕ,
      {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = a}.ncard = t := by
  sorry

#well_defined_obligations erdos_849
attribute [well_defined by
  refine (Set.finite_Iic a).subset ?_
  rintro n ⟨k, hk, h2k, rfl⟩
  have key : ∀ j, 1 ≤ j → j ≤ n / 2 → n ≤ n.choose j := by
    intro j hj1 hj2
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · exact (ih hj (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  exact key k hk (by omega)
  ] erdos_849

end Erdos849
