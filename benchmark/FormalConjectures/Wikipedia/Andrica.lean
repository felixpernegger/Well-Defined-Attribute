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

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/Andrica.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Andrica's conjecture

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Andrica%27s_conjecture)
- [Luan Alberto Ferreira, *Real exponential sums over primes and prime gaps*](https://arxiv.org/abs/2307.08725)
-/

/-! Mirrored from `FormalConjectures/Wikipedia/Andrica.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

open Filter
namespace Andrica

/--
**Andrica's conjecture**
The inequality $\sqrt{p_{n+1}}-\sqrt{p_n} < 1$ holds for all $n$, where $p_n$ is the $n$-th prime number.
-/
@[category research open, AMS 11]
theorem andrica_conjecture (n : ℕ) :
    Real.sqrt ((n+1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 := by
  sorry

#well_defined_obligations andrica_conjecture
attribute [well_defined by
  all_goals wd_erdos
  ] andrica_conjecture

/--
Ferreira proved that Andrica's conjecture is true for sufficiently large n.
-/
@[category research solved, AMS 11]
theorem andrica_conjecture.ferreira_large_n :
    ∀ᶠ n in atTop, Real.sqrt ((n+1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 := by
  sorry

#well_defined_obligations andrica_conjecture.ferreira_large_n
attribute [well_defined by
  all_goals try wd_eventually
  wd_pointwise
  all_goals wd_erdos
  ] andrica_conjecture.ferreira_large_n

end Andrica
