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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/104.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 104

*References:*
- [erdosproblems.com/104](https://www.erdosproblems.com/104)
- [El84] Elekes, G., *{$n$} points in the plane can determine $n^{3/2}$ unit circles*. Combinatorica
  (1984), 131.
- [Er75h] Erdős, P., *Some problems on elementary geometry*. Austral. Math. Soc. Gaz. (1975), 2-3.
- [Er81d] Erdős, P., *Some applications of graph theory and combinatorial methods to number theory
  and geometry*. Algebraic methods in graph theory, Vol. I, II (Szeged, 1978) (1981), 137-148.
- [Er92e] Erdős, Pál, *Some Unsolved problems in Geometry, Number Theory and Combinatorics*. Eureka
  (1992), 44-48.
- [HaMe86] Harborth, Heiko and Mengersen, Ingrid, *Point sets with many unit circles*. Discrete
  Math. (1986), 193--197.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/104.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter
open scoped EuclideanGeometry

namespace Erdos104

open EuclideanGeometry

-- port: added, to prove the conditions of the definitions below.
open scoped Classical in
/-- There are finitely many unit circles through at least three points of `P`, at most
`2 ^ #P`: such a circle is determined by the points of `P` on it (two distinct circles meet in at
most two points). -/
theorem unitCircles_finite (P : Finset ℝ²) :
    {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}.Finite ∧
      {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}.ncard ≤ 2 ^ P.card := by
  have hf (s : Sphere ℝ²) : {p ∈ (P : Set ℝ²) | p ∈ s} = ↑(P.filter (· ∈ s)) := by ext; simp
  have hinj : Set.InjOn (fun s : Sphere ℝ² => P.filter (· ∈ s))
      {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} := by
    intro s₁ h₁ s₂ _ heq
    by_contra hne
    have h3 : 2 < (P.filter (· ∈ s₁)).card := by
      have := h₁.2; rw [hf, Set.ncard_coe_finset] at this; omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h3
    have ha' := ha; have hb' := hb; have hc' := hc
    simp only at heq
    rw [heq] at ha' hb' hc'
    simp only [Finset.mem_filter] at ha hb hc ha' hb' hc'
    rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two finrank_euclideanSpace_fin hne hab
      ha.2 hb.2 hc.2 ha'.2 hb'.2 hc'.2 with h | h
    · exact hac h.symm
    · exact hbc h.symm
  have hmaps : Set.MapsTo (fun s : Sphere ℝ² => P.filter (· ∈ s))
      {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} ↑P.powerset :=
    fun s _ => Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _))
  refine ⟨Set.Finite.of_finite_image ((P.powerset.finite_toSet).subset hmaps.image_subset) hinj, ?_⟩
  calc _ ≤ (↑P.powerset : Set (Finset ℝ²)).ncard := Set.ncard_le_ncard_of_injOn _ hmaps hinj
    _ = 2 ^ P.card := by rw [Set.ncard_coe_finset, Finset.card_powerset]

-- port: the dumped conditions (finiteness of the points of `P` on a circle and of the circles)
-- are proved.
/-- The number of distinct unit circles containing at least three points of `P`. -/
@[well_defined by
  all_goals first
    | exact P.finite_toSet.subset fun _ hp => hp.1
    | exact (unitCircles_finite P).1]
noncomputable def unitCircleCount (P : Finset ℝ²) : ℕ :=
  Set.ncard {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}

/-- The set of unit-circle counts attained by configurations of `n` points in the plane. -/
@[well_defined]
noncomputable def possibleUnitCircleCounts (n : ℕ) : Set ℕ :=
  {k | ∃ P : Finset ℝ², P.card = n ∧ unitCircleCount P = k}

/-- The maximum number of qualifying unit circles attained by a configuration of `n` points. -/
-- port: `Nonempty` (`ℝ²` is infinite) and `BddAbove` (by `2 ^ n`) are proved instead of being
-- conditions.
@[well_defined by
  · obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq ℝ² n
    exact ⟨_, P, hP, rfl⟩
  · exact ⟨2 ^ n, by rintro k ⟨P, hP, rfl⟩; exact hP ▸ (unitCircles_finite P).2⟩]
noncomputable def maxUnitCircleCount (n : ℕ) : ℕ :=
  sSup (possibleUnitCircleCounts n)

/--
Given $n$ points in $\mathbb{R}^2$ the number of distinct unit circles containing at least three points is $o(n^2)$.
-/
@[category research open, AMS 52]
theorem erdos_104 :
    (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

#well_defined_obligations erdos_104
attribute [well_defined] erdos_104

end Erdos104
