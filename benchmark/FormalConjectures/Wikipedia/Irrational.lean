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

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/Irrational.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Open questions on irrationality of numbers

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Irrational_number#Open_questions)
-/

/-! Mirrored from `FormalConjectures/Wikipedia/Irrational.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

open Real

local notation "e" => exp 1

-- See also corresponding transcendence conjectures
-- in `FormalConjectures.Wikipedia.SchanuelsConjecture`

namespace Irrational

/-- Are $e$ and $\pi$ algebraically independent? -/
@[category research open, AMS 33]
theorem algebraicIndependent_e_pi :
    answer(sorry) ↔ AlgebraicIndependent ℚ ![e, π] := by
  sorry

#well_defined_obligations algebraicIndependent_e_pi
attribute [well_defined] algebraicIndependent_e_pi

/--
Is $e + \pi$ irrational?
-/
@[category research open, AMS 33]
theorem irrational_e_plus_pi :
    answer(sorry) ↔ Irrational (e + π) := by
  sorry

#well_defined_obligations irrational_e_plus_pi
attribute [well_defined] irrational_e_plus_pi

/--
Is $e \pi$ irrational?
-/
@[category research open, AMS 33]
theorem irrational_e_times_pi :
    answer(sorry) ↔ Irrational (e * π) := by
  sorry

#well_defined_obligations irrational_e_times_pi
attribute [well_defined] irrational_e_times_pi

/--
Is $e ^ e$ irrational?
-/
@[category research open, AMS 33]
theorem irrational_e_to_e :
    answer(sorry) ↔ Irrational (e ^ e) := by
  sorry

#well_defined_obligations irrational_e_to_e
attribute [well_defined by
  all_goals wd_arith
  ] irrational_e_to_e

/--
Is $\pi ^ e$ irrational?
-/
@[category research open, AMS 33]
theorem irrational_pi_to_e :
    answer(sorry) ↔ Irrational (π ^ e) := by
  sorry

#well_defined_obligations irrational_pi_to_e
attribute [well_defined by
  all_goals wd_arith
  ] irrational_pi_to_e

/--
Is $\pi ^ \pi$ irrational?
-/
@[category research open, AMS 33]
theorem irrational_pi_to_pi :
    answer(sorry) ↔ Irrational (π ^ π) := by
  sorry

#well_defined_obligations irrational_pi_to_pi
attribute [well_defined by
  all_goals wd_arith
  ] irrational_pi_to_pi

/--
Is $\ln(\pi)$ irrational?
-/
@[category research open, AMS 33]
theorem irrational_ln_pi :
    answer(sorry) ↔ Irrational (log π) := by
  sorry

#well_defined_obligations irrational_ln_pi
attribute [well_defined by
  all_goals wd_arith
  ] irrational_ln_pi

/--
Is the Euler-Mascheroni constant $\gamma$ irrational?
-/
@[category research open, AMS 33]
theorem irrational_eulerMascheroniConstant :
    answer(sorry) ↔ Irrational eulerMascheroniConstant := by
  sorry

#well_defined_obligations irrational_eulerMascheroniConstant
attribute [well_defined] irrational_eulerMascheroniConstant

/--
Is the Catalan constant $$G = \sum_{n=0}^∞ (-1)^n / (2n + 1)^2 \approx 0.91596$$ irrational?
-/
@[category research open, AMS 11 33]
theorem irrational_catalanConstant :
    answer(sorry) ↔ Irrational catalanConstant := by
  sorry

#well_defined_obligations irrational_catalanConstant
attribute [well_defined] irrational_catalanConstant

end Irrational
