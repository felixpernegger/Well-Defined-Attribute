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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/1135.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 1135

The Collatz conjecture states that for any positive integer $n$, there exists a natural
number $m$ such that the $m$-th term of the sequence is 1.

*References:*
- [erdosproblems.com/1135](https://www.erdosproblems.com/1135)
- [Gu04] Guy, Richard K., Unsolved problems in number theory. (2004), xviii+437.
- [La10] Lagarias, Jeffrey C., The {$3x+1$} problem: an overview. (2010), 3--29.
- [La16] Lagarias, Jeffrey C., Erdős, Klarner, and the {$3x+1$} problem. Amer. Math. Monthly
  (2016), 753--776.
- [La85] Lagarias, Jeffrey C., The {$3x+1$} problem and its generalizations. Amer. Math. Monthly
  (1985), 3--23.

This file points to the canonical formalization in
`FormalConjectures.Wikipedia.CollatzConjecture`.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/1135.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

-- ported: inlined from `FormalConjectures/Wikipedia/CollatzConjecture.lean`, which the upstream file imports.

namespace CollatzConjecture

/--
Consider the following operation on the natural numbers:
If the number is even, divide it by two.
If the number is odd, triple it and add one.
-/
@[well_defined if [Even n → (2 : ℕ) ∣ n,
    Even n → (2 : ℕ) ≠ (0 : ℕ)]
  by all_goals try wd_conds]
def collatzStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

/--
Now form a sequence beginning with any positive integer, where each subsequent term is obtained
by applying the operation defined above to the previous term.
The **Collatz conjecture** states that for any positive integer $n$, there exists a natural number
$m$ such that the $m$-th term of the sequence is 1.
-/
@[category research open, AMS 11 37]
theorem collatz_conjecture (n : ℕ) (hn : n > 0) : ∃ m, collatzStep^[m] n = 1 := by
  sorry

end CollatzConjecture

namespace Erdos1135

/-- The Collatz conjecture states that for any positive integer $n$, there exists a natural
number $m$ such that the $m$-th term of the sequence is 1. -/
@[category research open, AMS 11 37]
theorem erdos_1135 : type_of% CollatzConjecture.collatz_conjecture := by sorry

#well_defined_obligations erdos_1135
attribute [well_defined] erdos_1135

end Erdos1135
