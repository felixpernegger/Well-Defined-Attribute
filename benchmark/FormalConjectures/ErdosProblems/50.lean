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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/50.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 50

*References:*
* [erdosproblems.com/50](https://www.erdosproblems.com/50)
* [Er95] Erdős, Paul, Some of my favourite problems in number theory, combinatorics, and geometry.
Resenhas (1995), 165-186.
* [Sch38] Schoenberg, I. J. "On asymptotic distributions of arithmetical functions."
Transactions of the American Mathematical Society 39.2 (1936): 315-330.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/50.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter Set MeasureTheory Topology
open scoped Nat Topology

namespace Erdos50

/--
A function $f : \mathbb{R} \to \mathbb{R}$ is the asymptotic distribution function of the values
of $\varphi(n)/n$ if for all $c \in [0, 1]$, the natural density of $\{n : \varphi(n) < cn\}$
exists and equals $f(c)$.
-/
@[well_defined]
def IsDistributionOfPhiRatio (f : ℝ → ℝ) : Prop :=
  ∀ c ∈ Icc (0 : ℝ) 1, {n : ℕ | (φ n : ℝ) < c * n}.HasDensity (f c)

/--
A function $f : \mathbb{R} \to \mathbb{R}$ is purely singular (or singular continuous) on a set
$s \subseteq \mathbb{R}$ if it is continuous on $s$ and its derivative within $s$ equals zero
almost everywhere on $s$ with respect to Lebesgue measure.
-/
@[well_defined if [ContinuousOn f s → ∀ (x : ℝ), DifferentiableWithinAt ℝ f s x]
  by
    wd_pointwise
    all_goals try wd_conds]
def IsPurelySingularOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ContinuousOn f s ∧ ∀ᵐ x ∂(volume.restrict s), derivWithin f s x = 0

/--
Schoenberg [Sch38] proved that the asymptotic distribution function of $\varphi(n)/n$ exists.
That is, for any $c \in [0, 1]$, the proportion of integers $n \le N$ satisfying $\varphi(n)/n < c$
approaches a limit as $N \to \infty$. This limit function is the cumulative distribution function
of the values of $\varphi(n)/n$.
-/
@[category research solved, AMS 11]
theorem erdos_50_schoenberg : ∃ f : ℝ → ℝ, IsDistributionOfPhiRatio f := by
  sorry

#well_defined_obligations erdos_50_schoenberg
attribute [well_defined] erdos_50_schoenberg

/--
Erdős [Er95] proved that the distribution function of $\varphi(n)/n$ is purely singular on
$[0, 1]$: it is continuous there, but its derivative is zero almost everywhere on $[0, 1]$.
-/
@[category research solved, AMS 11]
theorem erdos_50_singular (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    IsPurelySingularOn f (Icc 0 1) := by
  sorry

-- junk, benign: `derivWithin f s x` is junk `0` where `f` is not differentiable; `f` is monotone on
-- `[0, 1]` (a distribution function), hence differentiable a.e. (Lebesgue), so inside `∀ᵐ` the
-- junk points form a null set.
#well_defined_obligations erdos_50_singular
attribute [well_defined] erdos_50_singular

/--
Let $f$ be the asymptotic distribution function of $\varphi(n)/n$, so that for each $c \in [0,1]$,
$f(c)$ is the natural density of $\{n : \varphi(n) < cn\}$. Is it true that there is no $x$ such
that the derivative $f'(x)$ exists and is positive?
-/
@[category research open, AMS 11]
theorem erdos_50 : answer(sorry) ↔ ∀ᵉ (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f),
    ¬∃ x ∈ Icc (0 : ℝ) 1, ∃ y > 0, HasDerivWithinAt f y (Icc 0 1) x := by
  sorry

#well_defined_obligations erdos_50
attribute [well_defined] erdos_50

end Erdos50
