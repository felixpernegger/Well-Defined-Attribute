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

-- port: ported from `old/benchmark/FormalConjectures/GreensOpenProblems/35.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Ben Green's Open Problem 35

Estimate the infimum of the $L^p$ norm of the self-convolution of a nonnegative integrable
function supported on $[0,1]$ with total integral $1$.

We model a function `f : [0,1] → ℝ≥0` as a function `f : ℝ → ℝ` that is nonnegative, integrable,
supported on `[0,1]`, and has total integral `1`.

*References:*
- [Ben Green's Open Problem 35](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.35)
- [Gr01](https://people.maths.ox.ac.uk/greenbj/papers/number-of-squares-and-Bh%5Bg%5D.pdf)
  B. J. Green, *The number of squares and $B_h[g]$-sets*, Acta Arith. 100 (2001), no. 4, 365-390.
- [CS17](https://arxiv.org/abs/1403.7988)
  A. Cloninger and S. Steinerberger, *On suprema of autoconvolutions with an application to Sidon
  sets*, Proc. Amer. Math. Soc. 145 (2017), no. 8, 3191-3200.
- [MV10](https://arxiv.org/abs/0907.1379)
  M. Matolcsi and C. Vinuesa, *Improved bounds on the supremum of autoconvolutions*,
  J. Math. Anal. Appl. 372 (2010), 439-447.
- [AE25](https://arxiv.org/abs/2506.13131)
  A. Novikov et al., *AlphaEvolve: A coding agent for scientific and algorithmic discovery*,
  arXiv:2506.13131 (2025), Appendix B.1.
- [GGTW25](https://arxiv.org/abs/2511.02864)
  B. Georgiev, J. Gómez-Serrano, T. Tao and A. Z. Wagner, *Mathematical exploration and discovery
  at scale*, arXiv:2511.02864 (2025), Section 6.2.

The constants of [CS17], [MV10], [AE25] and [GGTW25] are stated for functions supported on
$[-1/4, 1/4]$; rescaling to $[0, 1]$ halves them.
-/

/-! Mirrored from `FormalConjectures/GreensOpenProblems/35.lean` (formal-conjectures) by
`old/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`old/benchmark/README.md` for the source and the markers, and
`old/benchmark/FormalConjectures/GreensOpenProblems/RESULTS.md` for the triage. -/

namespace Green35

open MeasureTheory
open scoped Convolution ENNReal

/-- A nonnegative integrable function on $[0,1]$ with total integral $1$. -/
@[well_defined if [@MeasureTheory.Integrable _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace f MeasureTheory.volume → (∀ (x : ℝ), (0 : ℝ) ≤ f x) → Function.support f ⊆ Set.Icc (0 : ℝ) (1 : ℝ) → CompleteSpace ℝ,
    @MeasureTheory.Integrable _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace f MeasureTheory.volume → (∀ (x : ℝ), (0 : ℝ) ≤ f x) → Function.support f ⊆ Set.Icc (0 : ℝ) (1 : ℝ) → @MeasureTheory.Integrable ℝ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace (fun (x : ℝ) ↦ f x) MeasureTheory.volume]
  by all_goals try wd_conds]
def IsUnitIntervalDensity (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ (∀ x, 0 ≤ f x) ∧ Function.support f ⊆ .Icc (0 : ℝ) 1 ∧ ∫ x, f x = 1

/-- The infimum of $\|f \ast f\|_p$ over unit-interval densities. -/
@[well_defined]
noncomputable def c (p : ℝ≥0∞) : ℝ≥0∞ :=
  sInf { r | ∃ f, IsUnitIntervalDensity f ∧ r = eLpNorm (f ⋆ f) p }

/-- Lower bound for $c(p)$ for $1 < p \le \infty$, improving the known value $\sqrt{4/7}$ at
$p = 2$ or the known value $0.64$ at $p = \infty$. -/
@[category research open, AMS 26 28 42]
theorem green_35.lower :
    let lb : ℝ≥0∞ → ℝ≥0∞ := answer(sorry)
    (∀ p, 1 < p → lb p ≤ c p) ∧
      (ENNReal.ofReal (Real.sqrt (4 / 7)) < lb 2 ∨ 0.64 < lb ∞) := by
  sorry

-- junk, benign: `c.WellDefinedAt` asks that `f ⋆ f` converge at every point, for every density `f`;
-- it diverges e.g. at `x = 1` for `f x ∝ |x - 1/2| ^ (-1/2)` on `[0, 1]`, where Mathlib's convolution
-- is `0`. For integrable `f`, `f ⋆ f` is integrable, so this happens only on a null set, invisible
-- to `eLpNorm`.
#well_defined_obligations green_35.lower
attribute [well_defined] green_35.lower

/-- Upper bound for $c(p)$ for $1 < p \le \infty$, improving the best-known value $0.7516$ at
$p = \infty$. -/
@[category research open, AMS 26 28 42]
theorem green_35.upper :
    let ub : ℝ≥0∞ → ℝ≥0∞ := answer(sorry)
    (∀ p, 1 < p → c p ≤ ub p) ∧ ub ∞ < 0.7516 := by
  sorry

-- junk, benign: `f ⋆ f` diverges on a null set for some densities `f` (see `green_35.lower`).
#well_defined_obligations green_35.upper
attribute [well_defined] green_35.upper

/-  Known bounds and comparisons. -/
namespace variants

/-- Lower bound for $c(2)$ from Green's first paper ([Gr01]); the constant is `sqrt(4/7)` (about 0.7559). -/
@[category research solved, AMS 26 28 42]
theorem c_2_lower : ENNReal.ofReal (Real.sqrt (4 / 7)) ≤ c 2 := by
  sorry

-- junk, benign: `f ⋆ f` diverges on a null set for some densities `f` (see `green_35.lower`).
#well_defined_obligations c_2_lower
attribute [well_defined] c_2_lower

/-- Best-known lower bound for $c(\infty)$ due to Cloninger and Steinerberger ([CS17]). -/
@[category research solved, AMS 26 28 42]
theorem c_inf_lower : 0.64 ≤ c ∞ := by
  sorry

-- junk, benign: `f ⋆ f` diverges on a null set for some densities `f` (see `green_35.lower`).
#well_defined_obligations c_inf_lower
attribute [well_defined] c_inf_lower

/-- Upper bound for $c(\infty)$ due to Matolcsi and Vinuesa ([MV10]); their step function has
autoconvolution supremum $1.50972\ldots$, which rescales to $0.75486\ldots$. -/
@[category research solved, AMS 26 28 42]
theorem c_inf_upper : c ∞ ≤ 0.7549 := by
  sorry

-- junk, benign: `f ⋆ f` diverges on a null set for some densities `f` (see `green_35.lower`).
#well_defined_obligations c_inf_upper
attribute [well_defined] c_inf_upper

/-- Upper bound for $c(\infty)$ found by AlphaEvolve ([AE25]) and recorded in Green's 2025
update; the step function there has autoconvolution supremum at most $1.5053$, which rescales to
$0.75265$. -/
@[category research solved, AMS 26 28 42]
theorem c_inf_upper_ae25 : c ∞ ≤ 0.75265 := by
  sorry

-- junk, benign: `f ⋆ f` diverges on a null set for some densities `f` (see `green_35.lower`).
#well_defined_obligations c_inf_upper_ae25
attribute [well_defined] c_inf_upper_ae25

/-- Best-known upper bound for $c(\infty)$ ([GGTW25], §6.2): a step function with autoconvolution
supremum at most $1.5032$, which rescales to $0.7516$. -/
@[category research solved, AMS 26 28 42]
theorem c_inf_upper_ggtw25 : c ∞ ≤ 0.7516 := by
  sorry

-- junk, benign: `f ⋆ f` diverges on a null set for some densities `f` (see `green_35.lower`).
#well_defined_obligations c_inf_upper_ggtw25
attribute [well_defined] c_inf_upper_ggtw25

/-- A comparison bound from Young's inequality. -/
@[category textbook, AMS 26 28 42]
theorem c_inf_lower_young : (c 2) ^ 2 ≤ c ∞ := by
  sorry

-- junk, benign: `f ⋆ f` diverges on a null set for some densities `f` (see `green_35.lower`).
#well_defined_obligations c_inf_lower_young
attribute [well_defined] c_inf_lower_young

end variants

end Green35
