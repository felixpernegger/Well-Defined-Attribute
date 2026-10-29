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
import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/390.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops hypotheses that the obligations or their proofs need (e.g. a
-- condition implying an obligation through a `∀`, or names used by `intro`).
set_option well_defined.pruneContext false


/-!
# Erdős Problem 390

*References:*
 - [erdosproblems.com/390](https://www.erdosproblems.com/390)
 - [EGS82] Erdős, P., R. K. Guy, and J. L. Selfridge. "Another Property of 239 and some related
    questions." Congr. Numer. 34 (1982): 243-257.
 -
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/390.lean` (formal-conjectures) by
`scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open scoped Nat
open Filter Asymptotics Real

namespace Erdos390

/-- Let `f n` be the smallest integer for which `n!` can be represented as the product of distinct
integers greater than n, the largest of which is `f n`. -/
@[well_defined if [∀ (m k : ℕ) (f : ℕ → ℕ), StrictMono f → n < f (0 : ℕ) → (1 : ℕ) ≤ k,
    Set.Nonempty (α := ℕ) {m : ℕ | ∃ (k : ℕ) (f : ℕ → ℕ), StrictMono f ∧ n < f (0 : ℕ) ∧ f (k - (1 : ℕ)) = m ∧ ∏ i < k, f i = n !},
    BddBelow (α := ℕ) {m : ℕ | ∃ (k : ℕ) (f : ℕ → ℕ), StrictMono f ∧ n < f (0 : ℕ) ∧ f (k - (1 : ℕ)) = m ∧ ∏ i < k, f i = n !}]
  by all_goals try wd_conds]
noncomputable def f (n : ℕ) : ℕ := sInf {m : ℕ | ∃ k, ∃ f : ℕ → ℕ, StrictMono f ∧
  n < f 0 ∧ f (k - 1) = m ∧ ∏ i < k, f i = n !}

/-- `f n - 2 * n = θ (n / log n)`. This is proved in [EGS82]. -/
@[category research solved, AMS 11]
theorem erdos_390.variants.theta :
    (fun n => f n - 2 * n : ℕ → ℝ) =Θ[atTop] (fun n => n / log (n : ℝ)) := by
  sorry

#well_defined_obligations erdos_390.variants.theta
attribute [well_defined by all_goals try wd_eventually] erdos_390.variants.theta

/-- Does there exists a constant `c` such that `f n - 2 * n ~ c * (n / log n)`? -/
@[category research open, AMS 11]
theorem erdos_390 :
    answer(sorry) ↔ ∃ c,
      (fun n => f n - 2 * n : ℕ → ℝ) ~[atTop] (fun n => c * n / log (n : ℝ)) := by
  sorry

#well_defined_obligations erdos_390
attribute [well_defined by all_goals try wd_eventually] erdos_390

end Erdos390
