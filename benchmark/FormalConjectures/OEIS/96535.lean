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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/96535.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Recurrence $a(n) = (a(n-1) + a(n-2)) \pmod n$

$a(0) = a(1) = 1$; $a(n) = (a(n-1) + a(n-2)) \pmod n$.

*References:*
- [A096535](https://oeis.org/A096535)-/

/-! Mirrored from `FormalConjectures/OEIS/96535.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA96535

/-- Recurrence $a(n) = (a(n-1) + a(n-2)) \pmod n$. -/
-- ported: recursive, so explicit conditions instead of `for body`, certified below.
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (a (n + 1) + a n) % (n + 2)

#well_defined_obligations a
attribute [well_defined] a

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by rfl

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by rfl

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by rfl

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by rfl

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by rfl

/--
All numbers appear infinitely often, i.e., for every number $k \ge 0$ and every frequency $f > 0$
there is an index $i$ such that $a(i) = k$ is the $f$-th occurrence of $k$ in the sequence.
- _Klaus Brockhaus_, Aug 29 2006
-/
@[category research open, AMS 11]
theorem conjecture (k : ℕ) (N : ℕ) : ∃ i : ℕ, i > N ∧ a i = k := by
  sorry

#well_defined_obligations conjecture
attribute [well_defined] conjecture

end OeisA96535
