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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/180017.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Difference of digit sums in base 3 and base 2

Difference of sums of digits of $n$ in ternary and in binary:
$$a(n) = \sum \mathrm{digits}_3(n) - \sum \mathrm{digits}_2(n).$$

*References:*
- [A180017](https://oeis.org/A180017)-/

/-! Mirrored from `FormalConjectures/OEIS/180017.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA180017

/-- Difference of sums of digits of $n$ in ternary and in binary. -/
@[well_defined]
def a (n : ℕ) : ℤ :=
  (Nat.digits 3 n).sum - (Nat.digits 2 n).sum

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by norm_num [a]

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by norm_num [a]

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by norm_num [a]

@[category test, AMS 11]
theorem a_3 : a 3 = -1 := by norm_num [a]

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by norm_num [a]

/--
"This sequence is positive on average, since 1/log(3) > 1/log(4). Do all integers appear
infinitely often?" - Charles R Greathouse IV, Feb 07 2013-/
@[category research open, AMS 11]
theorem conjecture (z : ℤ) : Set.Infinite {n : ℕ | a n = z} := by
  sorry

#well_defined_obligations conjecture
attribute [well_defined] conjecture

end OeisA180017
