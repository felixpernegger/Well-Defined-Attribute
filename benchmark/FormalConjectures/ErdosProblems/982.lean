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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/982.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 982

*Reference:* [erdosproblems.com/982](https://www.erdosproblems.com/982)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/982.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open EuclideanGeometry

namespace Erdos982

/--
If $n$ distinct points in $\mathbb{R}^2$ form a convex polygon then some vertex has at least
$\lfloor\frac{n}{2}\rfloor$ different distances to other vertices.
-/
@[category research open, AMS 52]
theorem erdos_982 (n : ℕ) (hn : 3 ≤ n) (p : Fin n → ℝ²) (hp : Function.Injective p)
    (hp' : EuclideanGeometry.IsConvexPolygon p) :
    ∃ (i : Fin n), { d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j) }.ncard ≥ n / 2 := by
  sorry

-- intended truncation: `n / 2` is `⌊n / 2⌋`, as in the docstring. The set of distances is finite
-- (proved).
#well_defined_obligations erdos_982
attribute [well_defined by
  all_goals try exact (Set.finite_range _).subset (by rintro _ ⟨j, -, rfl⟩; exact ⟨j, rfl⟩)
  ] erdos_982

end Erdos982
