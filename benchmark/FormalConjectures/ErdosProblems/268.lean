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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/268.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 268

*Reference:*
 - [erdosproblems.com/268](https://www.erdosproblems.com/268)
 - [KoTa24] Kova\vC, V. and Tao T., On several irrationality problems for Ahmes series.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/268.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos268

/-- Let `X` be the set of points in `Fin d → ℝ` of the shape
`fun i : Fin d => ∑' n : A, (1 : ℝ) / (n + i)` for some infinite subset `A ⊆ ℕ` such that
`1 / n` is summable over `A`. `X` has nonempty interior. This is proved in [KoTa24].
--/
@[category research solved, AMS 40 54, formal_proof using lean4 at
  "https://gist.githubusercontent.com/madeve-unipi/62a8f68cdb4864b85b81a6752dcb0aa4/raw/5793aaa51089c25c37d8d63f60540367f6abe506/Erdos268.lean"]
theorem erdos_268 (d : ℕ) : (interior {x : Fin d → ℝ | ∃ A : Set ℕ, A.Infinite ∧
    Summable (fun n : A => (1 : ℝ) / n ) ∧
    x = fun i : Fin d => ∑' n : A, (1 : ℝ) / (n + i)}).Nonempty := by
  sorry

-- junk, benign: `0 ∈ A` gives the terms `1 / 0 = 0` (in the hypothesis and at `i = 0`); such `A`
-- only add to `X` the points `x(A \ {0}) + (0, 1, 1/2, …)`, a translate of part of the intended
-- set, which cannot hurt the claim that `X` has nonempty interior. The `tsum`s converge.
#well_defined_obligations erdos_268
attribute [well_defined by all_goals try wd_eventually] erdos_268

end Erdos268
