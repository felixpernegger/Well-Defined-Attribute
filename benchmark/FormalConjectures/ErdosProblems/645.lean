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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/645.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 645

*References:*
- [erdosproblems.com/645](https://www.erdosproblems.com/645)
- [BrLa99] Brown, Tom C. and Landman, Bruce M., Monochromatic arithmetic progressions with large
  differences. Bull. Austral. Math. Soc. (1999), 21--35.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/645.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos645

/--
If ℕ is $2$-coloured then there must exist a monochromatic three-term arithmetic progression
$x,x+d,x+2d$ such that $d>x$.

This was first proved by Brown and Landman [BrLa99], who in fact show that this is always possible
with $d>f(x)$ for any increasing function $f$.

This was formalized in Lean by Alexeev using Aristotle and ChatGPT.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/main/src/v4.24.0/ErdosProblems/Erdos645.lean"]
theorem erdos_645 (c : ℕ → Bool) : ∃ x d, 0 < x ∧ x < d ∧
    (∃ C, c x = C ∧ c (x + d) = C ∧ c (x + 2 * d) = C) := by
  sorry

#well_defined_obligations erdos_645
attribute [well_defined] erdos_645

end Erdos645
