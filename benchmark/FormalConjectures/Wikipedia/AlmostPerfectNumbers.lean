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

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/AlmostPerfectNumbers.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Non-Power-of-2 Almost Perfect Numbers Conjecture

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Almost_perfect_number)
- [mathworld](https://mathworld.wolfram.com/AlmostPerfectNumber.html)
-
-/

/-! Mirrored from `FormalConjectures/Wikipedia/AlmostPerfectNumbers.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

namespace AlmostPerfectNumbers

open Nat

open scoped ArithmeticFunction.sigma

/--
A number is almost perfect if the sum of its divisors is equal to $2n - 1$.
-/
@[well_defined if [n ≠ (0 : ℕ)]
  by all_goals try wd_conds]
def AlmostPerfect (n : ℕ) : Prop :=
  1 + σ 1 n = 2 * n

/--
**Non-Power-of-2 Almost Perfect Numbers Conjecture.**
Does there exist an almost perfect number that is not a power of 2?
-/
@[category research open, AMS 11]
theorem exists_almost_perfect_not_power_of_two :
    answer(sorry) ↔ ∃ n : ℕ, AlmostPerfect n ∧ ¬ ∃ k : ℕ, n = 2^k := by
  sorry

-- junk, benign: `σ 1 0 = 0`, so `AlmostPerfect 0` is false, as intended (`0` is no witness).
#well_defined_obligations exists_almost_perfect_not_power_of_two
attribute [well_defined] exists_almost_perfect_not_power_of_two

end AlmostPerfectNumbers
