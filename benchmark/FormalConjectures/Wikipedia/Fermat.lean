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

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/Fermat.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Open questions about Fermat numbers

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Fermat_number)
-/

/-! Mirrored from `FormalConjectures/Wikipedia/Fermat.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

namespace Fermat

/--
Are Fermat numbers composite for all `n > 4`?
-/
@[category research open, AMS 11]
theorem fermat_number_are_composite : answer(sorry) ↔ ∀ n > 4, ¬Prime n.fermatNumber := by
  sorry

#well_defined_obligations fermat_number_are_composite
attribute [well_defined] fermat_number_are_composite

/--
Are there infinitely many Fermat primes?
-/
@[category research open, AMS 11]
theorem infinite_fermat_primes : answer(sorry) ↔ Infinite {n : ℕ | Prime n.fermatNumber} := by
  sorry

#well_defined_obligations infinite_fermat_primes
attribute [well_defined] infinite_fermat_primes

/--
Are there infinitely many composite Fermat numbers?
-/
@[category research open, AMS 11]
theorem infinite_fermat_composite : answer(sorry) ↔ Infinite {n : ℕ | ¬Prime n.fermatNumber} := by
  sorry

#well_defined_obligations infinite_fermat_composite
attribute [well_defined] infinite_fermat_composite

/--
Does a Fermat number exist that is not square-free?
-/
@[category research open, AMS 11]
theorem exists_fermat_not_squarefree : answer(sorry) ↔ ∃ n : ℕ, ¬Squarefree n.fermatNumber := by
  sorry

#well_defined_obligations exists_fermat_not_squarefree
attribute [well_defined] exists_fermat_not_squarefree

end Fermat
