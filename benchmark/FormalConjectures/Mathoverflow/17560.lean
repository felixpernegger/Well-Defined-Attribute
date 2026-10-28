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

-- port: ported from `Archive/benchmark/FormalConjectures/Mathoverflow/17560.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-! # Mathoverflow 17560


*Reference:* [mathoverflow/17560](https://mathoverflow.net/questions/17560)
asked by user [Alon-Amit](https://mathoverflow.net/users/25/alon-amit)
-/

/-! Mirrored from `FormalConjectures/Mathoverflow/17560.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Mathoverflow/RESULTS.md` for the triage. -/

namespace Mathoverflow17560

/--
If $2^x$ and $3^x$ are integers, then $x$ must be an integer.
-/
@[category research open, AMS 11 13]
theorem mathoverflow_17560 {x : ℝ} (hx : ∃ m : ℕ, (2 : ℝ) ^ x = m) (hx' : ∃ m : ℕ, (3 : ℝ) ^ x = m) :
    ∃ m : ℕ, x = m := by
  sorry

#well_defined_obligations mathoverflow_17560
attribute [well_defined] mathoverflow_17560

/--
If for each natural number $n$ the number $n^x$ is an integer then $x$ must also be an integer.
-/
@[category textbook, AMS 11 13]
theorem mathoverflow_17560.variants.all_nats {x : ℝ} (hx : ∀ n : ℕ, ∃ m : ℕ, (n : ℝ) ^ x = m) :
    ∃ m : ℕ, x = m := by
  sorry

-- junk, benign (excluding): `(n : ℝ) ^ x` at `n = 0` with `x < 0` is the junk `0 ^ x = 0`, a
-- natural number, so the hypothesis holds trivially at `n = 0`; `0 ^ x` is meaningless for `x < 0`,
-- and the problem tacitly quantifies over `n ≥ 1` (the conclusion follows from `n = 2, 3, …`).
#well_defined_obligations mathoverflow_17560.variants.all_nats
attribute [well_defined] mathoverflow_17560.variants.all_nats

/--
If $2^x$, $3^x$ and $5^x$ are integers, then $x$ must be an integer.
-/
@[category textbook, AMS 11 13]
theorem mathoverflow_17560.variants.with_5 {x : ℝ} (hx : ∃ m : ℕ, (2 : ℝ) ^ x = m)
    (hx' : ∃ m : ℕ, (3 : ℝ) ^ x = m) (hx'' : ∃ m : ℕ, (5 : ℝ) ^ x = m) : ∃ m : ℕ, x = m := by
  sorry

#well_defined_obligations mathoverflow_17560.variants.with_5
attribute [well_defined] mathoverflow_17560.variants.with_5
end Mathoverflow17560
-- TODO(Paul-Lez): add the implications
