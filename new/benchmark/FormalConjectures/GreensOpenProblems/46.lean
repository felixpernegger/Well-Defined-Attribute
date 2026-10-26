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

-- port: ported from `old/benchmark/FormalConjectures/GreensOpenProblems/46.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Ben Green's Open Problem 46

What is the largest $y$ for which one may cover the interval $[y]$ by residue classes $a_p \pmod{p}$, one for each prime $p \leq x$?

*References:*
- [Gr24] [Ben Green's Open Problem 46](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.46)
- [FGK18] Ford, K., Green, B., Konyagin, S., Maynard, J., & Tao, T. (2018). Long gaps between primes.
  Journal of the American Mathematical Society, 31(1), 65-105.
- [Iw78] Iwaniec, Henryk. "On the problem of Jacobsthal." Demonstratio Mathematica 11.1 (1978): 225-232.
-/

/-! Mirrored from `FormalConjectures/GreensOpenProblems/46.lean` (formal-conjectures) by
`old/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`old/benchmark/README.md` for the source and the markers, and
`old/benchmark/FormalConjectures/GreensOpenProblems/RESULTS.md` for the triage. -/

namespace Green46

open Filter
open scoped Asymptotics

/-- Given $x$ and $y$, can we cover the interval $[1, y]$ by residue classes $a_p \pmod p$
for each prime $p \le x$? -/
@[well_defined]
def IsCoveredByResidues (x y : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m ≡ a p [MOD p]

/-- The maximum $y$ for a given $x$, cast to a real number for asymptotics. -/
@[well_defined]
noncomputable def maxY (x : ℕ) : ℝ :=
  ((sSup { y | IsCoveredByResidues x y } : ℕ) : ℝ)

-- sorry: `0` is covered (`Icc 1 0 = ∅`); by the Chinese remainder theorem some
-- `m ∈ [1, ∏_{p ≤ x} p]` has `m ≡ a p + 1 [MOD p]` for every prime `p ≤ x`, so no
-- `y ≥ ∏_{p ≤ x} p` is covered.
-- port: old `well_defined_iff` (its conditions are those of the definition above now; the proof may help to prove them):
-- | well_defined_iff (x : ℕ) : maxY x if [] := by
-- |   sorry

/-- Best-known lower bound [Ra38]. -/
@[well_defined if [(0 : ℝ) < (↑x : ℝ),
    (0 : ℝ) < Real.log (↑x : ℝ),
    (0 : ℝ) < Real.log (Real.log (↑x : ℝ)),
    Real.log (Real.log (↑x : ℝ)) ≠ (0 : ℝ)]
  by all_goals try wd_conds]
noncomputable def bestLower (x : ℕ) : ℝ :=
  (x : ℝ) * Real.log (x : ℝ) * Real.log (Real.log (Real.log (x : ℝ))) / Real.log (Real.log (x : ℝ))

/-- Best-known upper bound [Iw78]. -/
@[well_defined]
noncomputable def bestUpper (x : ℕ) : ℝ := (x : ℝ) ^ 2

/-- We conjecture that the best-known lower bound can be improved. -/
@[category research open, AMS 11]
theorem green_46.improve_lower :
    let ans := (answer(sorry) : ℕ → ℝ)
    (bestLower =o[atTop] ans) ∧ (ans ≪ maxY) := by
  sorry

-- junk, benign: `bestLower x` takes `log (log (log x))` and divides by `log (log x)`, junk for
-- `x ≤ 2` (`log (log x) ≤ 0`); `=o[atTop]` and `≪` do not see small `x`.
#well_defined_obligations green_46.improve_lower
attribute [well_defined] green_46.improve_lower

/-- We conjecture that the best-known upper bound can be improved. -/
@[category research open, AMS 11]
theorem green_46.improve_upper :
    let ans := (answer(sorry) : ℕ → ℝ)
    (ans =o[atTop] bestUpper) ∧ (maxY ≪ ans) := by
  sorry

#well_defined_obligations green_46.improve_upper
attribute [well_defined] green_46.improve_upper

/-- It seems very likely that we must have $y \ll x^{1+o(1)}$ [Gr24]. -/
@[category research open, AMS 11]
theorem green_46.improve_upper_conjectured :
    ∃ o : ℕ → ℝ, (o =o[atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
      maxY ≪ fun x ↦ (x : ℝ) ^ (1 + o x) := by
  sorry

-- junk, benign: `(x : ℝ) ^ (1 + o x)` at `x = 0` is junk if `1 + o 0 < 0`; `≪` does not see
-- `x = 0`.
#well_defined_obligations green_46.improve_upper_conjectured
attribute [well_defined] green_46.improve_upper_conjectured

/-- Best known lower bound: $y \gg x \frac{\log x \log \log \log x}{\log \log x}$ [Ra38]. -/
@[category research solved, AMS 11]
theorem green_46.variants.lower :
    bestLower ≪ maxY := by
  sorry

-- junk, benign: `bestLower x` takes `log (log (log x))` and divides by `log (log x)`, junk for
-- `x ≤ 2` (`log (log x) ≤ 0`); `=o[atTop]` and `≪` do not see small `x`.
#well_defined_obligations green_46.variants.lower
attribute [well_defined] green_46.variants.lower

/-- Best known upper bound: $y \ll x^2$ [Iw78]. -/
@[category research solved, AMS 11]
theorem green_46.variants.upper :
    maxY ≪ bestUpper := by
  sorry

#well_defined_obligations green_46.variants.upper
attribute [well_defined] green_46.variants.upper

-- TODO(jeangud) Add similar problem mentioned in [Gr24, Problem 46]

end Green46
