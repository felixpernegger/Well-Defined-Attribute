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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/41.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false



/-!
# No powers as partition numbers

There are no partition numbers $a(k)$ of the form $x^m$, with $x,m$ integers $>1$.

*Reference:* [A41](https://oeis.org/A41)
-/

/-! Mirrored from `FormalConjectures/OEIS/41.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA41

open Nat

/-- The `n`-th partition number. -/
@[well_defined]
def a (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide

--TODO: these were previously proven with `native_decide`,
-- but really, one should rove the recurrence relation and use that
@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by
  sorry --this was previously proven using `native_decide`

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by
  sorry --this was previously proven using `native_decide`

@[category test, AMS 11]
theorem a_4 : a 4 = 5 := by
  sorry --this was previously proven using `native_decide`

@[category test, AMS 11]
theorem a_5 : a 5 = 7 := by
  sorry --this was previously proven using `native_decide`

/--
There are no partition numbers $a(k)$ of the form $x^m$, with $x,m$ integers $>1$.
See comment by Zhi-Wei Sun (Dec 02 2013).
-/
@[category research open, AMS 11]
theorem noPowerPartitionNumber : answer(sorry) ↔ ∀ k, ¬IsPerfectPower (a k) := by
  sorry

#well_defined_obligations noPowerPartitionNumber
attribute [well_defined] noPowerPartitionNumber

end OeisA41
