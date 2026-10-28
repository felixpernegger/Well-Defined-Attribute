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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/175.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 175

*References:*
- [erdosproblems.com/175](https://www.erdosproblems.com/175)
- [Sa85] A. Sárközy, *On divisors of binomial coefficients, I*, J. Number Theory 20
  (1985), 70–80.
- [GrRa96] A. Granville and O. Ramaré, *Explicit bounds on exponential sums and the scarcity
  of squarefree binomial coefficients*, Mathematika 43 (1996), 73–107.
- [Ve95] G. Velammal, *Is the binomial coefficient $\binom{2n}{n}$ square free?*,
  Hardy-Ramanujan Journal 18 (1995), 23–45.

Sárközy proved the assertion for all sufficiently large `n`; Granville--Ramaré and Velammal
independently proved the full range `n ≥ 5`.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/175.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos175

/--
Show that, for any $n\geq 5$, the binomial coefficient $\binom{2n}{n}$ is not squarefree.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos175.lean#L678"]
theorem erdos_175 (n : ℕ) (hn : 5 ≤ n) :
    ¬ Squarefree ((2 * n).choose n) := by
  sorry

#well_defined_obligations erdos_175
attribute [well_defined] erdos_175

-- TODO: Formalise the related questions and results listed in the additional material.

end Erdos175
