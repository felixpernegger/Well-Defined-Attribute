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

-- port: ported from `Archive/benchmark/FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_7.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Bugeaud Collection of Conjectures and Open Questions: Confined Powers of Non-Pisot Numbers

*References:*
  - [Bug12a] Bugeaud, Yann. "Distribution modulo one and Diophantine approximation."
    Vol. 193. Cambridge University Press, 2012. Chapter 10.
  - [Bug12b] Bugeaud, Yann, and Nikolay Moshchevitin. "On fractional parts of powers
    of real numbers close to 1." Mathematische Zeitschrift 271.3 (2012): 627-637.
-/

/-! Mirrored from `FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_7.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Books/RESULTS.md` for the triage. -/

namespace Bugeaud07

/--
Problem 10.7. Let $\varepsilon$ be a positive real number. Are there arbitrarily
large real numbers $\alpha$ such that $\alpha$ is not a Pisot number and all the
fractional parts $\{\alpha^n\}$, $n \ge 1$, are lying in an interval of length
$\varepsilon / \alpha$? [Bug12b]
-/
@[category research open, AMS 11]
theorem problem_10_7 : answer(sorry) ↔
    ∀ ε : ℝ, 0 < ε → ∀ M : ℝ, ∃ α : ℝ, M < α ∧ ¬ IsPisot α ∧
      ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → Int.fract (α ^ n) ∈ Set.Icc c (c + ε / α) := by
  sorry

-- junk, benign: `ε / α` at `α = 0` (`0` is not Pisot, and `{0 ^ n} = 0 ∈ [0, 0]`); it only
-- serves `M < 0`, and every `M ≥ 0` asks for an `α > M ≥ 0` anyway.
#well_defined_obligations problem_10_7
attribute [well_defined] problem_10_7

end Bugeaud07
