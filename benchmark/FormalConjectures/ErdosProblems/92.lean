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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/92.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 92

Both questions here are disproved, by way of Erdős Problem 90. The source says so directly: this
is a stronger form of the unit distance conjecture, so the disproof of that conjecture disproves
these too. See `FormalConjectures.ErdosProblems.«90»`.

*Reference:* [erdosproblems.com/92](https://www.erdosproblems.com/92)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/92.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter
open scoped EuclideanGeometry

namespace Erdos92

/--
For a given point `x` and a set of other points, this function finds the maximum number of points
that lie on a single circle centered at `x`. It does this by grouping the other points by their
distance to `x` and finding the size of the largest group.
-/
-- port: the dumped conditions (`sSup` of a nonempty, bounded set) replaced by the equivalent
-- `(points.erase x).Nonempty` (the set is finite, hence bounded).
@[well_defined if (points.erase x).Nonempty by
  all_goals try first
    | exact Finset.bddAbove _
    | exact Finset.coe_nonempty.2 ((h_wd.image _).image _)]
noncomputable def maxEquidistantPointsAt (x : ℝ²) (points : Finset ℝ²) : ℕ :=
  letI otherPoints := points.erase x
  letI distances := otherPoints.image (dist x)
  sSup (distances.image fun d ↦ (otherPoints.filter fun p ↦ dist x p = d).card)

/--
This property holds for a set of points `A` if every point `x` in `A` has at least `k` other
points from `A` that are equidistant from `x`.
-/
-- port: the dumped condition `A.Nonempty → ∀ x ∈ A, well_defined% (maxEquidistantPointsAt x A)`
-- written out (the guard `A.Nonempty` is redundant).
@[well_defined if ∀ x ∈ A, (A.erase x).Nonempty]
def hasMinEquidistantProperty (k : ℕ) (A : Finset ℝ²) : Prop :=
  A.Nonempty ∧ ∀ x ∈ A, k ≤ maxEquidistantPointsAt x A

/--
The set of all possible values `k` for which there exists a set of `n` points
satisfying the `hasMinEquidistantProperty k`. The function `f(n)` will be the supremum of this set.
-/
-- port: the dumped condition (`hasMinEquidistantProperty k points` well defined for all `points`
-- of size `n`) replaced by the equivalent `n ≠ 1`.
@[well_defined if n ≠ 1 by
  all_goals try
    intro x hx
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx]
    have := Finset.card_pos.2 ⟨x, hx⟩
    omega]
noncomputable def possible_f_values (n : ℕ) : Set ℕ :=
  {k | ∃ (points : Finset ℝ²) (_ : points.card = n), hasMinEquidistantProperty k points}

/--
A sanity check to ensure the set of possible `f(n)` values is bounded above. A trivial bound is
`n`, since the points equidistant from any `x` form a subset of the other `n - 1` points.
This ensures `sSup` is well-defined.
-/
@[category test, AMS 52]
theorem possible_f_values_BddAbove (n : ℕ) : BddAbove (possible_f_values n) := by
  refine ⟨n, fun k hk => ?_⟩
  obtain ⟨points, hcard, ⟨x, hx⟩, hall⟩ := hk
  refine (hall x hx).trans ?_
  unfold maxEquidistantPointsAt
  refine csSup_le' fun m hm => ?_
  rw [Finset.mem_coe, Finset.mem_image] at hm
  obtain ⟨d, hd, rfl⟩ := hm
  calc ((points.erase x).filter fun p => dist x p = d).card
      ≤ (points.erase x).card := Finset.card_filter_le _ _
    _ ≤ points.card := Finset.card_erase_le
    _ = n := hcard

/--
Let $f(n)$ be maximal such that there exists a set $A$ of $n$ points in $\mathbb^2$
in which every $x \in A$ has at least $f(n)$ points in $A$ equidistant from $x$.
-/
-- port: the dumped condition `BddAbove (possible_f_values n)` dropped: it is
-- `possible_f_values_BddAbove`.
@[well_defined if [n ≠ 1, (possible_f_values n).Nonempty] by
  all_goals try exact possible_f_values_BddAbove n]
noncomputable def f (n : ℕ) : ℕ := sSup <| possible_f_values n

/--
Is it true that $f(n)\leq n^{o(1)}$?

The source records this as disproved: "This is a stronger form of the unit distance conjecture
(see [90]). As such the recent disproof of [90] also disproves this." That disproof is
`Erdos90.erdos_90`, which this repository already records as `research solved` with the answer
`False`.
-/
@[category research solved, AMS 52]
theorem erdos_92.variants.weak : answer(False) ↔ ∃ o : ℕ → ℝ,
  o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ n, (f n : ℝ) ≤ n^(o n) := by
  sorry

#well_defined_obligations erdos_92.variants.weak
attribute [well_defined] erdos_92.variants.weak

/--
Or even $f(n) < n^{c/\log\log n}$ for some constant $c > 0$?

Also disproved, and by the weak form rather than separately: since $c/\log\log n \to 0$, the bound
$n^{c/\log\log n}$ is of the form $n^{o(1)}$, so this statement implies
`erdos_92.variants.weak` and is false whenever that one is.
-/
@[category research solved, AMS 52]
theorem erdos_92.variants.strong : answer(False) ↔
    ∃ c > 0, ∀ᶠ n in atTop, (f n : ℝ) ≤ n^(c / (n : ℝ).log.log) := by
  sorry

#well_defined_obligations erdos_92.variants.strong
attribute [well_defined by all_goals try wd_eventually] erdos_92.variants.strong

-- TODO(firsching): formalize the rest of the remarks

end Erdos92
