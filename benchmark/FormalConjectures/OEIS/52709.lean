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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/52709.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false

/-!
# Expansion of g.f. $(1-\sqrt{1-4x-4x^2})/(2(1+x))$

The $n$-th term $a(n)$ is given by
$$a(n) = \sum_{k=0}^{n-1} \frac{1}{k+1} \binom{2k}{k} \binom{k}{n-1-k}$$

*References:*
- [A052709](https://oeis.org/A052709)-/

/-! Mirrored from `FormalConjectures/OEIS/52709.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA52709

/-- $a(n) = \sum_{k=0}^{n-1} \frac{1}{k+1} \binom{2k}{k} \binom{k}{n-1-k}$. -/
-- `k + 1 ∣ C(2k, k)` (Catalan numbers), and `k < n` in the subtractions.
@[well_defined by
  intro x hx
  simp only [Finset.mem_range] at hx
  have hc : x + 1 ∣ (2 * x).choose x := by
    rw [← Nat.centralBinom_eq_two_mul_choose]; exact Nat.succ_dvd_centralBinom x
  exact ⟨hc, by omega, by omega, by omega⟩]
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, ((Nat.choose (2 * k) k) / (k + 1)) * (Nat.choose k (n - 1 - k))

@[category test, AMS 5 11]
theorem a_0 : a 0 = 0 := by
  decide

@[category test, AMS 5 11]
theorem a_1 : a 1 = 1 := by
  decide

@[category test, AMS 5 11]
theorem a_2 : a 2 = 1 := by
  decide

@[category test, AMS 5 11]
theorem a_3 : a 3 = 3 := by
  decide

@[category test, AMS 5 11]
theorem a_4 : a 4 = 9 := by
  decide

@[category test, AMS 5 11]
theorem a_5 : a 5 = 31 := by
  decide

/-- A list of natural numbers is composed of positive integers. -/
@[well_defined]
def isPositiveList (l : List ℕ) : Prop :=
  ∀ x ∈ l, 0 < x

/-- A list covers an initial interval of positive integers if the set of
    its elements is $\{1, 2, \dots, \max(l)\}$. -/
@[well_defined]
def coversInitialInterval (l : List ℕ) : Prop :=
  isPositiveList l ∧
  let s := l.toFinset
  match s.max with
  | some max_s => ∀ m : ℕ, 0 < m → (m ∈ s ↔ m ≤ max_s)
  | none => l.isEmpty

/-- A list has a non-decreasing subsequence of length 3 (the pattern $x \le y \le z$). -/
@[well_defined]
def hasNondecreasingPattern3 (l : List ℕ) : Prop :=
  ∃ (i j k : Fin l.length),
    i < j ∧ j < k ∧ l.get i ≤ l.get j ∧ l.get j ≤ l.get k

/-- A list avoids the pattern $x \le y \le z$ if it does not have a non-decreasing
subsequence of length 3. -/
@[well_defined]
def avoidsPatternXYZ (l : List ℕ) : Prop :=
  ¬ hasNondecreasingPattern3 l

/-- The set of sequences of length $n-1$ satisfying the conditions of the conjecture. -/
@[well_defined if [∀ (l : List ℕ), (1 : ℕ) ≤ n]
  by all_goals try wd_conds]
def sequencesCountedByA052709 (n : ℕ) : Set (List ℕ) :=
  { l : List ℕ | l.length = n - 1 ∧ coversInitialInterval l ∧ avoidsPatternXYZ l }

/--
Conjecture: for $n > 0$, $a(n)$ is also the number of sequences of length $n - 1$ covering an
initial interval of positive integers and avoiding three terms
$(\dots, x, \dots, y, \dots, z, \dots)$ such that $x \le y \le z$.
- Gus Wiseman, Jun 17 2021
-/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at "https://github.com/epoch-research/LeanOpenProblems-results/blob/f02efd9a8c5fc6a735d2a90c33e24f7278ce0ffc/runs/oeis-full-50usd-ant-j0j0g4uzligm1k41/oeis_52709_conjecture_0/Submission/Spec.lean#L1289"]
theorem conjecture (n : ℕ) (hn : 0 < n) [Fintype (sequencesCountedByA052709 n)] :
    a n = Fintype.card (sequencesCountedByA052709 n) := by
  sorry

#well_defined_obligations conjecture
attribute [well_defined] conjecture

end OeisA52709
