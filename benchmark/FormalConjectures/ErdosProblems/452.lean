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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/452.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 452

*Reference:* [erdosproblems.com/452](https://www.erdosproblems.com/452)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/452.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos452

open scoped ArithmeticFunction.omega

/-- The greatest length of an interval in $[x,2x]$ on which
$\omega(n) > \log\log n$ everywhere. -/
@[well_defined if [∀ (len start : ℕ), x ≤ start → start + len ≤ (2 : ℕ) * x + (1 : ℕ) → ∀ n ∈ Finset.Ico start (start + len), (0 : ℝ) < (↑n : ℝ),
    ∀ (len start : ℕ), x ≤ start → start + len ≤ (2 : ℕ) * x + (1 : ℕ) → ∀ n ∈ Finset.Ico start (start + len), (0 : ℝ) < Real.log (↑n : ℝ),
    ∀ (len start : ℕ), x ≤ start → start + len ≤ (2 : ℕ) * x + (1 : ℕ) → ∀ n ∈ Finset.Ico start (start + len), n ≠ (0 : ℕ),
    ∀ i ≤ x + (1 : ℕ), ∀ (start : ℕ), x ≤ start → start + i ≤ (2 : ℕ) * x + (1 : ℕ) → ∀ n ∈ Finset.Ico start (start + i), (0 : ℝ) < (↑n : ℝ),
    ∀ i ≤ x + (1 : ℕ), ∀ (start : ℕ), x ≤ start → start + i ≤ (2 : ℕ) * x + (1 : ℕ) → ∀ n ∈ Finset.Ico start (start + i), (0 : ℝ) < Real.log (↑n : ℝ),
    ∀ i ≤ x + (1 : ℕ), ∀ (start : ℕ), x ≤ start → start + i ≤ (2 : ℕ) * x + (1 : ℕ) → ∀ n ∈ Finset.Ico start (start + i), n ≠ (0 : ℕ),
    ∃ i ≤ x + (1 : ℕ), ∃ (start : ℕ), x ≤ start ∧ start + i ≤ (2 : ℕ) * x + (1 : ℕ) ∧ ∀ n ∈ Finset.Ico start (start + i), Real.log (Real.log (↑n : ℝ)) < (↑((ArithmeticFunction.cardDistinctFactors : ℕ → ℕ) n) : ℝ)]
  by all_goals try wd_conds]
noncomputable def largeOmegaIntervalLength (x : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun len ↦ ∃ start, x ≤ start ∧ start + len ≤ 2 * x + 1 ∧
      ∀ n ∈ Finset.Ico start (start + len),
        Real.log (Real.log (n : ℝ)) < (ω n : ℝ))
    (x + 1)

/-- Determine the largest length of an interval in $[x,2x]$ on which
$\omega(n) > \log\log n$ everywhere. -/
@[category research open, AMS 11]
theorem erdos_452 : largeOmegaIntervalLength = answer(sorry) := by
  sorry

-- junk, benign: only for `x ≤ 1` can the interval contain `n = 0, 1`, where `log (log n)` and
-- `ω 0` are junk (both make the condition false); the informal question is about large `x`.
#well_defined_obligations erdos_452
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals try exact ⟨0, by omega, x, le_rfl, by omega, by simp⟩
  ] erdos_452

end Erdos452
