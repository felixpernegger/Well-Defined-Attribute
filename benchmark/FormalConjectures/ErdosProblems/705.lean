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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/705.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 705

*References:*
- [erdosproblems.com/705](https://www.erdosproblems.com/705)
- [OD99] P. O'Donnell, High girth unit-distance graphs. PhD Dissertation, Rutgers University (1999).
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/705.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos705

open scoped EuclideanGeometry
open SimpleGraph

/--
Let $G$ be a finite unit distance graph in $\mamthbb{R}^2$.
Is there some $k$ such that if $G$ has girth $≥ k$, then $\chi(G) ≤ 3$?

The general case was solved by O'Donnell [OD99], who constructed finite unit distance graphs with
chromatic number $4$ and arbitrarily large girth.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos705.lean#L8323"]
theorem erdos_705:
  answer(False) ↔ ∃ k, ∀ V : Set ℝ², V.Finite →
    (UnitDistancePlaneGraph V).girth ≥ k → (UnitDistancePlaneGraph V).chromaticNumber ≤ 3 := by
  sorry

-- junk, benign (overtagging): `girth` is tagged `¬IsAcyclic`, but `girth = ⊤` for forests is the
-- convention, and then `girth ≥ k` holds, as intended.
#well_defined_obligations erdos_705
attribute [well_defined] erdos_705


-- TODO: add statements for the concrete constructions in the additional material

end Erdos705
