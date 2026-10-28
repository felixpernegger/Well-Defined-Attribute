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

-- port: ported from `Archive/benchmark/FormalConjectures/GreensOpenProblems/53.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false

-- ported: Mathlib v4.35.0-rc2 does not synthesize `Module (ZMod 2) (𝔽₂ n)` over the
-- semiring of `ZMod 2` as a field (`DivisionRing`, `FiniteDimensional`) without this.
set_option backward.isDefEq.respectTransparency false


/-!
# Green's Open Problem 53

*References:*
- [Gr24] [Green's Open Problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.53)

-/

/-! Mirrored from `FormalConjectures/GreensOpenProblems/53.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/GreensOpenProblems/RESULTS.md` for the triage. -/

open Filter Function Real
open scoped Pointwise

namespace Green53

/--
Suppose that $\mathbb{F}_2^n$ is partitioned in to sets $A_1, ..., A_K$.
Does $2A_i$ contain a coset of codimension $O_K(1)$ for some $i$?
-/
@[category research open, AMS 5 11]
theorem green_53 :
    answer(sorry) ↔ ∃ (c : ℕ → ℕ), ∀ (n K : ℕ) (A : Fin K → Set (𝔽₂ n)),
      (⋃ i, A i) = Set.univ →
      Pairwise (Disjoint on A) →
      ∃ (i : Fin K) (S : AffineSubspace (ZMod 2) (𝔽₂ n)),
        (S : Set (𝔽₂ n)) ⊆ A i + A i ∧
        n ≤ Module.finrank (ZMod 2) S.direction + c K := by
  sorry

#well_defined_obligations green_53
attribute [well_defined by
  all_goals wd_lt_tactics
  ] green_53

-- TODO(jgd): Implement variants from Green's comments [Gr24].

end Green53
