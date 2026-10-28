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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/959.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 959

*Reference:* [erdosproblems.com/959](https://www.erdosproblems.com/959)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/959.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos959

open EuclideanGeometry Filter

noncomputable section

/-- The unordered index pairs, represented uniquely by the orientation `i < j`. -/
@[well_defined]
def indexPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun ij => ij.1 < ij.2

/-- The finite set of distinct distances determined by a configuration. -/
@[well_defined if [well_defined% (Erdos959.indexPairs n),
    ∀ (x : Fin n × Fin n), well_defined% (Erdos959.indexPairs n)]
  by all_goals try wd_conds]
def distanceValues {n : ℕ} (P : Fin n → ℝ²) : Finset ℝ :=
  (indexPairs n).image fun ij => dist (P ij.1) (P ij.2)

/-- $f(d)$: the number of unordered pairs in $P$ determining distance $d$. -/
@[well_defined if [well_defined% (Erdos959.indexPairs n),
    ∀ (x : Fin n × Fin n), well_defined% (Erdos959.indexPairs n)]
  by all_goals try wd_conds]
def frequency {n : ℕ} (P : Fin n → ℝ²) (d : ℝ) : ℕ :=
  ((indexPairs n).filter fun ij => dist (P ij.1) (P ij.2) = d).card

/-- For a fixed distance $d$, the largest multiplicity among all *other*
represented distances (`Finset.sup` returns $0$ when there is no other value). -/
@[well_defined if [well_defined% (Erdos959.distanceValues P),
    ∀ (d : ℝ), well_defined% (Erdos959.frequency P d)]
  by all_goals try wd_conds]
def runnerUpFrequency {n : ℕ} (P : Fin n → ℝ²) (d : ℝ) : ℕ :=
  ((distanceValues P).erase d).sup (frequency P)

/-- $f(d_1) - f(d_2)$: the gap between the largest and second-largest distance
multiplicities. The supremum over $d$ handles both a unique winner and a tie:
non-winners contribute $0$ by truncated subtraction, and tied winners also
contribute $0$. -/
@[well_defined if [well_defined% (Erdos959.distanceValues P),
    ∀ (d : ℝ), well_defined% (Erdos959.frequency P d),
    ∀ (d : ℝ), well_defined% (Erdos959.runnerUpFrequency P d),
    ∀ (d : ℝ), Erdos959.runnerUpFrequency P d ≤ Erdos959.frequency P d]
  by all_goals try wd_conds]
def multiplicityGap {n : ℕ} (P : Fin n → ℝ²) : ℕ :=
  (distanceValues P).sup fun d => frequency P d - runnerUpFrequency P d

/-- A configuration represents a set of size $n$ (injective) and has at least
two distinct distances, so that $d_2$ exists. -/
@[well_defined if [Function.Injective P → well_defined% (Erdos959.distanceValues P)]
  by all_goals try wd_conds]
def Admissible {n : ℕ} (P : Fin n → ℝ²) : Prop :=
  Function.Injective P ∧ 2 ≤ (distanceValues P).card

/-- A natural number occurs as the top-two multiplicity gap of some admissible
$n$-point configuration. -/
@[well_defined if [∀ (P : Fin n → EuclideanSpace ℝ (Fin (2 : ℕ))), well_defined% (Erdos959.Admissible P),
    ∀ (P : Fin n → EuclideanSpace ℝ (Fin (2 : ℕ))), Erdos959.Admissible P → well_defined% (Erdos959.multiplicityGap P)]
  by all_goals try wd_conds]
def AttainableGap (n g : ℕ) : Prop :=
  ∃ P : Fin n → ℝ², Admissible P ∧ multiplicityGap P = g

/-- The extremal quantity of the problem, $\max_{|A| = n} (f(d_1) - f(d_2))$. There
are `Nat.choose n 2` unordered pairs, so this is a valid finite search interval. -/
@[well_defined if [∀ (g : ℕ), well_defined% (Erdos959.AttainableGap n g),
    ∀ i ≤ n.choose (2 : ℕ), well_defined% (Erdos959.AttainableGap n i),
    ∃ i ≤ n.choose (2 : ℕ), Erdos959.AttainableGap n i]
  by all_goals try wd_conds]
def extremalGap (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (AttainableGap n) (Nat.choose n 2)

/--
Let $A\subseteq \mathbb{R}^2$ be a set of size $n$ and let $\{d_1,\ldots,d_k\}$ be
the set of distinct distances determined by $A$. Let $f(d)$ be the number of times
the distance $d$ is determined, ordered so that
$f(d_1)\geq f(d_2)\geq \cdots \geq f(d_k)$. Estimate
$$\max (f(d_1)-f(d_2)),$$
where the maximum is taken over all $A$ of size $n$ (this is `extremalGap n`).
-/
@[category research open, AMS 52]
theorem erdos_959 :
    (fun n ↦ (extremalGap n : ℝ)) =Θ[atTop] (answer(sorry) : ℕ → ℝ) := by
  sorry

#well_defined_obligations erdos_959
attribute [well_defined by all_goals try wd_eventually] erdos_959

/--
A superlinear lower bound: there is a $c>0$ with
$$\text{extremalGap}(n)\geq n^{1 + c/\log\log n}$$
for all large $n$, so $\max (f(d_1)-f(d_2))$ grows faster than any linear function
of $n$. Determining the exact order remains open, which is `erdos_959`.
-/
@[category research solved, AMS 52, formal_proof using lean4 at "https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-959/Research/FinalLowerBound.lean"]
theorem erdos_959.lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      (n : ℝ) ^ (1 + c / Real.log (Real.log n)) ≤ extremalGap n := by
  sorry

-- junk, benign: `log n`, `log (log n)` are junk only for `n ≤ 1`, and `extremalGap n` is junk `0`
-- only for `n ≤ 2` (no injective configuration with two distances); the claim is `∃ N, ∀ n ≥ N`.
-- The truncation in `frequency P d - runnerUpFrequency P d` is intended (see `multiplicityGap`).
#well_defined_obligations erdos_959.lower_bound
attribute [well_defined] erdos_959.lower_bound

end

end Erdos959
