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

-- port: ported from `Archive/benchmark/FormalConjectures/GreensOpenProblems/61.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Ben Green's Open Problem 61

*Reference:* [Ben Green's Open Problem 61](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#section.8 Problem 61)

This problem was originally considered by Erdős and Newman.
-/

/-! Mirrored from `FormalConjectures/GreensOpenProblems/61.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/GreensOpenProblems/RESULTS.md` for the triage. -/

open scoped Pointwise Topology
open Filter

namespace Green61
-- TODO(Paul-Lez): add the other two results
/--
Suppose that $A + A$ contains the first $n$ squares. Is $|A| \geq n^{1 - o(1)}$?

It is known that necessarily $|A| \geq n^{2/3 - o(1)}$, whilst in the other direction there do
exist such $A$ with $|A| \ll_C n / \log^C n$ for any $C$.
-/
@[category research open, AMS 11]
theorem green_61 :
    answer(sorry) ↔
      ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
        ∀ n : ℕ, n ≥ 1 → ∀ (A : Finset ℕ),
          (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A →
            (n : ℝ) ^ (1 - f n) ≤ A.card := by
  sorry

#well_defined_obligations green_61
attribute [well_defined by
  all_goals try wd_eventually
  intro h0
  exact absurd (Nat.cast_eq_zero.1 h0) (by omega)
  ] green_61

end Green61
