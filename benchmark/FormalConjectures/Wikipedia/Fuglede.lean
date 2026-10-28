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

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/Fuglede.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Fuglede's conjecture in dimensions 1 and 2

*References:*
- [Fuglede's conjecture](https://en.wikipedia.org/wiki/Fuglede%27s_conjecture)
-/

/-! Mirrored from `FormalConjectures/Wikipedia/Fuglede.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

namespace Fuglede

open MeasureTheory

/--
**Fuglede's conjecture** in dimension `n`: A bounded subset of ℝ^n with positive Lebesgue measure is spectral iff it tiles ℝ^n by translation.
-/
@[well_defined if [∀ (Ω : Set (Fin n → ℝ)), Bornology.IsBounded Ω → MeasurableSet Ω → ∀ (i : Fin n), MeasureTheory.SigmaFinite (α := ℝ) (m0 := MeasureTheory.MeasureSpace.toMeasurableSpace) MeasureTheory.volume]
  by all_goals try wd_conds]
def FugledeConjectureFor (n : ℕ) : Prop :=
  ∀ Ω : Set (Fin n → ℝ),
    Bornology.IsBounded Ω → MeasurableSet Ω → 0 < volume Ω →
      (isSpectral Ω ↔ tilesByTranslation Ω)

/--
**Fuglede's conjecture** in one dimension: A bounded subset of ℝ with positive Lebesgue measure is spectral iff it tiles ℝ by translation.
-/
@[category research open, AMS 42 46 47]
theorem FugledeConjecture.variants.dim_1 :
    answer(sorry) ↔ FugledeConjectureFor 1 := by
  sorry

#well_defined_obligations FugledeConjecture.variants.dim_1
attribute [well_defined by
  all_goals wd_lt_tactics
  ] FugledeConjecture.variants.dim_1

/--
**Fuglede's conjecture** in two dimensions: A bounded subset of ℝ^2 with positive Lebesgue measure is spectral iff it tiles ℝ^2 by translation.
-/
@[category research open, AMS 42 46 47]
theorem FugledeConjecture.variants.dim_2 :
    answer(sorry) ↔ FugledeConjectureFor 2 := by
  sorry

#well_defined_obligations FugledeConjecture.variants.dim_2
attribute [well_defined by
  all_goals wd_lt_tactics
  ] FugledeConjecture.variants.dim_2

/--
**Fuglede's conjecture** fails in every dimension $n \geq 3$: for each such $n$ there is a bounded
subset of $\mathbb{R}^n$ with positive Lebesgue measure that is spectral but does not tile
$\mathbb{R}^n$ by translation, or that tiles $\mathbb{R}^n$ by translation but is not spectral.
(Note that counterexamples in lower dimensions would also disprove the conjecture in higher
dimensions.)
-/
@[category research solved, AMS 42 46 47]
theorem FugledeConjecture.variants.dim_3_or_higher (n : ℕ) (hn : 3 ≤ n) :
    ¬ FugledeConjectureFor n := by
  sorry

#well_defined_obligations FugledeConjecture.variants.dim_3_or_higher
attribute [well_defined by
  all_goals wd_lt_tactics
  ] FugledeConjecture.variants.dim_3_or_higher

end Fuglede
