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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/1048.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 1048

*References:*
- [erdosproblems.com/1048](https://www.erdosproblems.com/1048)
- [EHP58] Erdős, P. and Herzog, F. and Piranian, G., *Metric properties of polynomials*.
  J. Analyse Math. (1958), 125-148.
- [Po61] Pommerenke, Ch., *On metric properties of complex polynomials*. Michigan Math. J.
  (1961), 97-115.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/1048.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

-- ported: inlined from `FormalConjectures/ErdosProblems/1043.lean`, which the upstream file imports.

namespace Erdos1043

open MeasureTheory Polynomial

/-- The set $\{ z \in \mathbb{C} : \lvert f(z)\rvert\leq 1\}$ -/
-- port: the trivial dumped condition `0 ≤ normSq (eval z f)` (from `‖·‖ = √(normSq ·)`) dropped
-- and proved.
@[well_defined by all_goals try exact Complex.normSq_nonneg _]
def levelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ ≤ 1}

/--
**Erdős Problem 1043**:
Let $f\in \mathbb{C}[x]$ be a monic polynomial.
Must there exist a straight line $\ell$ such that the projection of
$$\{ z: \lvert f(z)\rvert\leq 1\}$$
onto $\ell$ has measure at most $2$?

Pommerenke [Po61] proved that the answer is no.

The projection onto the line $\ell = \mathbb{R} u$ is measured with the Lebesgue measure of that
line, so `volume` of the projected set is its length.

This was formalized in Lean by Alexeev using Aristotle.
-/
@[category research solved, AMS 28 30,
formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/main/src/v4.24.0/ErdosProblems/Erdos1043.lean",
formal_proof using formal_conjectures at "https://github.com/XC0R/formal-conjectures/blob/7db17471701f15b125d1c36bc1fa5bb9b702d6be/FormalConjectures/ErdosProblems/1043.lean#L214"]
theorem erdos_1043 :
    answer(False) ↔ ∀ (f : ℂ[X]), f.Monic → f.degree ≥ 1 →
      ∃ (u : ℂ), ‖u‖ = 1 ∧
      volume ((ℝ ∙ u).orthogonalProjectionOnto '' levelSet f) ≤ 2 := by
  sorry

/--
On the other hand, Pommerenke also proved there always exists a line such that the projection has
measure at most 3.3.
-/
@[category research solved, AMS 28 30]
theorem erdos_1043.variants.weak :
    ∀ (f : ℂ[X]), f.Monic → f.degree ≥ 1 →
      ∃ (u : ℂ), ‖u‖ = 1 ∧
      volume ((ℝ ∙ u).orthogonalProjectionOnto '' levelSet f) ≤ 3.3 := by
  sorry

end Erdos1043

namespace Erdos1048

open Polynomial Erdos1043

/-- The set $\{ z \in \mathbb{C} : \lvert f(z)\rvert < 1\}$ -/
-- port: the trivial dumped condition `0 ≤ normSq (eval z f)` (from `‖·‖ = √(normSq ·)`) dropped
-- and proved.
@[well_defined by all_goals try exact Complex.normSq_nonneg _]
def openLevelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ < 1}

/--
If $f\in \mathbb{C}[x]$ is a monic polynomial with all roots satisfying
$\lvert z\rvert \leq r$ for some $0 < r < 2$, then must
$$\{ z: \lvert f(z)\rvert <1\}$$
have a connected component with diameter $>2-r$?

A problem of Erdős, Herzog, and Piranian [EHP58].

Pommerenke [Po61] proved the answer is no for $r>1$, showing that if $f(z)=z^n-r^n$ then
$\{ z: \lvert f(z)\rvert \leq 1\}$ has $n$ connected components, all with diameter
$\to 0$ as $n\to \infty$.
-/
@[category research solved, AMS 30, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos1048.lean"]
theorem erdos_1048 : answer(False) ↔
    ∀ (r : ℝ) (f : ℂ[X]), 0 < r → r < 2 → f.Monic → f.degree ≥ 1 → (∀ z ∈ f.roots, ‖z‖ ≤ r) →
      ∃ z ∈ openLevelSet f, ENNReal.ofReal (2 - r) <
        Metric.ediam (connectedComponentIn (openLevelSet f) z) := by
  sorry

#well_defined_obligations erdos_1048
attribute [well_defined by
  all_goals first | wd_lt_tactics | wd_erdos
  ] erdos_1048

/--
Pommerenke [Po61] proved the answer is no for $r>1$, showing that if $f(z)=z^n-r^n$ then
$\{ z: \lvert f(z)\rvert \leq 1\}$ has $n$ connected components, all with diameter
$\to 0$ as $n\to \infty$.
-/
@[category research solved, AMS 30]
theorem erdos_1048.variants.pommerenke_ncard_components (r : ℝ) (hr : 1 < r) (n : ℕ) (hn : 1 ≤ n)
    (f : ℂ[X]) (hf : f = (X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)) :
    {C : Set ℂ | ∃ z ∈ levelSet f, C = connectedComponentIn (levelSet f) z}.ncard = n := by
  sorry

#well_defined_obligations erdos_1048.variants.pommerenke_ncard_components
attribute [well_defined by
  -- sorry: the sublevel set of a nonzero polynomial has at most `deg f` components.
  sorry
  ] erdos_1048.variants.pommerenke_ncard_components

/--
Pommerenke [Po61] proved the answer is no for $r>1$, showing that if $f(z)=z^n-r^n$ then
$\{ z: \lvert f(z)\rvert \leq 1\}$ has $n$ connected components, all with diameter
$\to 0$ as $n\to \infty$.
-/
@[category research solved, AMS 30]
theorem erdos_1048.variants.pommerenke_diam_tendsto_zero (r : ℝ) (hr : 1 < r) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ f : ℂ[X], f = (X : ℂ[X]) ^ n - C ((r : ℂ) ^ n) →
      ∀ z ∈ levelSet f,
        Metric.ediam (connectedComponentIn (levelSet f) z) < ENNReal.ofReal ε := by
  sorry

#well_defined_obligations erdos_1048.variants.pommerenke_diam_tendsto_zero
-- port: the `normSq` obligations old proved here are proved at `levelSet` now.
attribute [well_defined by
  all_goals try wd_eventually
  ] erdos_1048.variants.pommerenke_diam_tendsto_zero

/--
On the other hand, if $0<r\leq 1$, then the answer is yes, as also shown by Pommerenke [Po61].
-/
@[category research solved, AMS 30]
theorem erdos_1048.variants.r_le_one (r : ℝ) (hr₀ : 0 < r) (hr₁ : r ≤ 1) (f : ℂ[X])
    (hmonic : f.Monic) (hdeg : f.degree ≥ 1) (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r) :
    ∃ z ∈ openLevelSet f, ENNReal.ofReal (2 - r) <
      Metric.ediam (connectedComponentIn (openLevelSet f) z) := by
  sorry

#well_defined_obligations erdos_1048.variants.r_le_one
attribute [well_defined by
  all_goals first | wd_lt_tactics | wd_erdos
  ] erdos_1048.variants.r_le_one

/--
If $0\leq r\leq 1/2$ then the component which contains $0$ must have diameter $\geq 2$, which
$f(z)=z^n$ shows is best possible.
-/
@[category research solved, AMS 30]
theorem erdos_1048.variants.diam_ge_two (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 2) (f : ℂ[X])
    (hmonic : f.Monic) (hdeg : f.degree ≥ 1) (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r) :
    2 ≤ Metric.ediam (connectedComponentIn (levelSet f) 0) := by
  sorry

#well_defined_obligations erdos_1048.variants.diam_ge_two
attribute [well_defined by
  all_goals first | wd_lt_tactics | wd_erdos
  ] erdos_1048.variants.diam_ge_two

/--
If $0\leq r\leq 1/2$ then the component which contains $0$ must have diameter $\geq 2$, which
$f(z)=z^n$ shows is best possible.
-/
@[category research solved, AMS 30]
theorem erdos_1048.variants.diam_ge_two_is_best (n : ℕ) (hn : 1 ≤ n) :
    Metric.ediam (connectedComponentIn (levelSet ((X : ℂ[X]) ^ n)) 0) = 2 := by
  sorry

#well_defined_obligations erdos_1048.variants.diam_ge_two_is_best
-- port: the `normSq` obligations old proved here are proved at `levelSet` now.
attribute [well_defined] erdos_1048.variants.diam_ge_two_is_best

/--
If $1/2<r\leq \frac{\sqrt{5}-1}{2}$ then the component which contains $0$ must have
diameter $>1/r$.
-/
@[category research solved, AMS 30]
theorem erdos_1048.variants.diam_gt_inv_r (r : ℝ) (hr₀ : 1 / 2 < r)
    (hr₁ : r ≤ (Real.sqrt 5 - 1) / 2) (f : ℂ[X]) (hmonic : f.Monic) (hdeg : f.degree ≥ 1)
    (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r) :
    ENNReal.ofReal (1 / r) < Metric.ediam (connectedComponentIn (levelSet f) 0) := by
  sorry

#well_defined_obligations erdos_1048.variants.diam_gt_inv_r
attribute [well_defined by
  all_goals first | wd_arith | wd_lt_tactics | wd_erdos
  ] erdos_1048.variants.diam_gt_inv_r

/--
If $\frac{\sqrt{5}-1}{2}\leq r\leq 1$ then the component which contains $0$ must have
diameter $>2-r^2$.
-/
@[category research solved, AMS 30]
theorem erdos_1048.variants.diam_gt_two_sub_sq (r : ℝ) (hr₀ : (Real.sqrt 5 - 1) / 2 ≤ r)
    (hr₁ : r ≤ 1) (f : ℂ[X]) (hmonic : f.Monic) (hdeg : f.degree ≥ 1)
    (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r) :
    ENNReal.ofReal (2 - r ^ 2) < Metric.ediam (connectedComponentIn (levelSet f) 0) := by
  sorry

#well_defined_obligations erdos_1048.variants.diam_gt_two_sub_sq
-- tool: with the discharger's proofs the certificate times out, so all obligations are proved
-- by hand.
set_option well_defined.autoDischarge false in
attribute [well_defined by
  · norm_num
  · norm_num
  · exact hmonic.ne_zero
  · exact Complex.normSq_nonneg _
  · have := Real.le_sqrt_of_sq_le (show (1 : ℝ) ^ 2 ≤ 5 by norm_num)
    nlinarith
  ] erdos_1048.variants.diam_gt_two_sub_sq

end Erdos1048
