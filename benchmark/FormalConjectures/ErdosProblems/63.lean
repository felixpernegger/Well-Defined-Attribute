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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/63.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 63

*References:*
- [erdosproblems.com/63](https://www.erdosproblems.com/63)
- [dBEr51] de Bruijn, N. G. and Erdős, P., *A colour problem for infinite graphs and a problem
  in the theory of relations*. Indag. Math. (1951), 369--373.
- [ErHa66] Erdős, P. and Hajnal, A., *On chromatic number of graphs and set-systems*.
  Acta Math. Acad. Sci. Hungar. (1966), 61-99.
- [LiMo20] Liu, Hong and Montgomery, Richard, *A solution to Erdős and Hajnal's odd cycle problem*.
  arXiv:2010.15802 (2020).
- [Re24] Reiher, C., *Graphs of large girth*. arXiv:2403.13571 (2024).
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/63.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos63

/--
Does every graph with infinite chromatic number contain a cycle of length $2^n$ for infinitely
many $n$?

Conjectured by Mihók and Erdős. Solved affirmatively following the work of Liu and Montgomery
[LiMo20].

The linked formal proof (Codex) states the conclusion as `{n | HasCycleLength G (2 ^ n)}.Infinite`,
with `HasCycleLength G m` unfolding to `m ∈ G.cycleLengths`.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos63.lean#L46"]
theorem erdos_63 :
    answer(True) ↔
      ∀ {V : Type*} (G : SimpleGraph V), G.chromaticNumber = ⊤ →
        ∀ N : ℕ, ∃ n ≥ N, 2 ^ n ∈ G.cycleLengths := by
  sorry

#well_defined_obligations erdos_63
attribute [well_defined] erdos_63

-- TODO: Add variants of the problem.

end Erdos63
