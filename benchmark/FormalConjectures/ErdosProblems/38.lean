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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/38.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 38

*Reference:*
- [erdosproblems.com/38](https://www.erdosproblems.com/38)
- [Er56](Erdős, P., Problems and results in additive number theory.
  Colloque sur la Théorie des Nombres, Bruxelles, 1955 (1956), 127-137.)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/38.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Set Pointwise

namespace Erdos38

open scoped Classical in
/--
Does there exist $B \subset \mathbb{N}$ which is not an additive basis,
but is such that for every set $A \subseteq \mathbb{N}$ of Schnirelmann density $\alpha$
and every $N$ there exists $b \in B$ such that
$$
  \lvert (A \cup (A+b)) \cap \{1, \ldots, N\} \rvert \geq (\alpha + f(\alpha)) N
$$
where $f(\alpha) > 0$ for $0 < \alpha < 1$?

Note: here Erdős seems to use a slightly weaker notion of an additive basis (see [Er56] at the top
of page 135). In particular, for this problem, a set is an additive basis of order $k$ if every
natural number can be written as a sum of _at most_ $k$ elements of the set, rather than as a sum of
_precisely_ $k$ elements.

A positive [solution](https://github.com/spicylemonade/erdos-38) was given by GPT 5.5 Pro
(prompted by gebyjaff, cleanup by Liam Price); in fact a sparse random set $B$ has this property,
with $f(\alpha)\gg \alpha (1-\alpha)^2$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
"https://www.erdosproblems.com/forum/thread/38#post-6131"]
theorem erdos_38 : answer(True) ↔
    ∃ B : Set ℕ, ¬ B.IsWeakAddBasis ∧ ∃ f : ℝ → ℝ, (∀ α, 0 < α → α < 1 → f α > 0) ∧
      ∀ (A : Set ℕ) (N : ℕ),
        let α := schnirelmannDensity A
        ∃ b ∈ B, (Ioc 0 N ∩ (A ∪ (A + {b}))).ncard ≥ (α + f α) * N := by
  sorry

#well_defined_obligations erdos_38
attribute [well_defined by
  all_goals wd_lt_tactics
  ] erdos_38

end Erdos38
