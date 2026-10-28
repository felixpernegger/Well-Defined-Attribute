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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/14.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false



/-!
# Erdős Problem 14

*Reference:* [erdosproblems.com/14](https://www.erdosproblems.com/14)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/14.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos14

open Asymptotics Filter


/--
The number of integers in $\{1,\ldots,N\}$ which are not representable in exactly one way
as the sum of two elements from $A$ (either because they are not representable at all, or
because they are representable in more than one way).
-/
@[well_defined if [(Set.Icc (1 : ℕ) N \ allUniqueSums A).Finite]
  by all_goals try wd_conds]
noncomputable def nonUniqueSumCount (A : Set ℕ) (N : ℕ) : ℝ :=
  ((Set.Icc 1 N) \ (allUniqueSums A)).ncard

@[well_defined if [(0 : ℝ) ≤ (↑N : ℝ),
    (↑N : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ),
    (↑N : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ) - ε]
  by all_goals try wd_conds]
noncomputable def almostSquareRoot (ε : ℝ) (N : ℕ) : ℝ :=
  N ^ (1/2 - ε)

@[well_defined if [(0 : ℝ) ≤ (↑N : ℝ)]
  by all_goals try wd_conds]
noncomputable def squareRoot (N : ℕ) : ℝ :=
  Real.sqrt N

/--
Let $A ⊆ \mathbb{N}$. Let $B ⊆ \mathbb{N}$ be the set of integers which are representable
in exactly one way as the sum of two elements from $A$. Is it true that for all
$\epsilon > 0$ and large $N$, $|\{1,\ldots,N\} \setminus B| \gg_\epsilon N^{1/2 - \epsilon}$?
-/
@[category research open, AMS 11]
theorem erdos_14.parts.i :
    answer(sorry) ↔ ∀ A, ∀ ε > 0, nonUniqueSumCount A ≫ almostSquareRoot ε := by sorry

#well_defined_obligations erdos_14.parts.i
attribute [well_defined by all_goals try wd_eventually] erdos_14.parts.i

/--
Is it possible that $|\{1,\ldots,N\} \setminus B| = o(N^\frac{1}{2})$?
-/
@[category research open, AMS 11]
theorem erdos_14.parts.ii :
    answer(sorry) ↔ ∃ (A : Set ℕ), IsLittleO atTop (nonUniqueSumCount A) squareRoot := by
  sorry

#well_defined_obligations erdos_14.parts.ii
attribute [well_defined by
  all_goals try wd_eventually
  wd_pointwise
  all_goals wd_lt_tactics
  ] erdos_14.parts.ii

end Erdos14
