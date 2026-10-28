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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/846.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 846

*Reference:* [erdosproblems.com/846](https://www.erdosproblems.com/846)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/846.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open EuclideanGeometry

namespace Erdos846

section Prelims

/-- We say a subset `A` of points in the plane is `ε`-non-trilinear if any subset
`B` of `A`, contains a non-trilinear subset `C` of size at least `ε|B|`. -/
@[well_defined]
def NonTrilinearFor (A : Set ℝ²) (ε : ℝ) : Prop :=
  ∀ B : Finset ℝ², ↑B ⊆ A → ∃ C ⊆ B,
    ε * B.card ≤ C.card ∧ NonTrilinear (C : Set ℝ²)

/-- We say a subset `A` of points in the plane is weakly non-trilinear if it is
a finite union of non-trilinear sets. -/
@[well_defined]
def WeaklyNonTrilinear (A : Set ℝ²) : Prop :=
  ∃ B : Finset (Set ℝ²), A = sSup B ∧ ∀ b ∈ B, NonTrilinear b

end Prelims

/--
**Erdős Problem 846**
Let `A ⊂ ℝ²` be an infinite set for which there exists some `ϵ>0` such that in any subset of `A`
of size `n` there are always at least `ϵn` with no three on a line.
Is it true that `A` is the union of a finite number of sets where no three are on a line?

In other words, prove or disprove the following statement: every infinite `ε`-non-trilinear subset of the
plane is weakly non-trilinar.
-/
@[category research solved, AMS 11, formal_proof using formal_conjectures at "https://github.com/google-deepmind/formal-conjectures/blob/2404258180688283e5141021c75464dc2acfb798/FormalConjectures/ErdosProblems/846.lean"]
theorem erdos_846 : answer(False) ↔ ∀ᵉ (A : Set ℝ²) (ε > 0), A.Infinite → NonTrilinearFor A ε →
    WeaklyNonTrilinear A := by
  sorry

#well_defined_obligations erdos_846
attribute [well_defined] erdos_846

end Erdos846
