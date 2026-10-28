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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/488.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 488

*Reference:* [erdosproblems.com/488](https://www.erdosproblems.com/488)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/488.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos488

/--
Let $A$ be a finite set and
$$B=\{ n \geq 1 : a\mid n\textrm{ for some }a\in A\}.$$
Is it true that, for every $m>n\geq \max(A)$,
$$\frac{\lvert B\cap [1,m]\rvert }{m}< 2\frac{\lvert B\cap [1,n]\rvert}{n}?$$
-/
@[category research open, AMS 5 11]
theorem erdos_488 : answer(sorry) ↔ ∀ (A : Finset ℕ), A.Nonempty →
    -- These are needed for the reasons outlined here: https://github.com/google-deepmind/formal-conjectures/pull/256
    0 ∉ A → 1 ∉ A →
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    ∀ᵉ (n : ℕ) (m > n), A.max ≤ n →
      ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
        2 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n := by
  sorry

#well_defined_obligations erdos_488
attribute [well_defined by
  all_goals
    first
      | (have : m ≠ 0 := by omega
         exact_mod_cast this)
      | (intro h0
         have hn : n = 0 := by exact_mod_cast h0
         subst hn
         obtain ⟨a, ha⟩ := ‹A.Nonempty›
         have h := WithBot.coe_le_coe.1 ((Finset.le_max ha).trans ‹A.max ≤ _›)
         have : a = 0 := by omega
         exact ‹0 ∉ A› (this ▸ ha))
  ] erdos_488

end Erdos488
