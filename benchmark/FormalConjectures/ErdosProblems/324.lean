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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/324.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 324

*Reference:* [erdosproblems.com/324](https://www.erdosproblems.com/324)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/324.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open scoped Polynomial

namespace Erdos324

/--
Does there exist a polynomial $f(x)\in\mathbb{Z}[x]$ such that all the sums $f(a)+f(b)$ with
$a < b$ nonnegative integers are distinct?
-/
@[category research open, AMS 11]
theorem erdos_324 : answer(sorry) ↔
    ∃ f : ℤ[X], {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ) := by
  sorry

#well_defined_obligations erdos_324
attribute [well_defined] erdos_324

/--
Probably $f(x) = x^5$ has the property that the sums $f(a)+f(b)$ with
$a < b$ nonnegative integers are distinct.
-/
@[category research open, AMS 11]
theorem erdos_324.variants.quintic : {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => a ^ 5 + b ^ 5 := by
  sorry

#well_defined_obligations erdos_324.variants.quintic
attribute [well_defined] erdos_324.variants.quintic

end Erdos324
