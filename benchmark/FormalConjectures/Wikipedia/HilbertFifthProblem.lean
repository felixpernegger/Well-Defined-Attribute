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

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/HilbertFifthProblem.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Hilbert's Fifth Problem

The actual formalization is in `FormalConjectures.HilbertProblems.«5»`.

Hilbert's fifth problem asks whether every locally Euclidean topological group admits a Lie group
structure. This was resolved affirmatively by Gleason, Montgomery, and Zippin in 1952.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Hilbert%27s_fifth_problem)
- [Gleason 1952](https://doi.org/10.2307/1969548)
- [Montgomery–Zippin 1952](https://doi.org/10.2307/1969549)
- [Tao's blog](https://terrytao.wordpress.com/2011/08/13/the-hilbert-smith-conjecture/)
-/

/-! Mirrored from `FormalConjectures/Wikipedia/HilbertFifthProblem.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

-- ported: inlined from `FormalConjectures/HilbertProblems/5.lean`, which the upstream file imports.

namespace Hilbert5

open scoped Manifold ContDiff Bundle

variable {G : Type*} [Group G] [TopologicalSpace G] {n : ℕ}

/-- The circle group admits a Lie group structure. -/
@[category test, AMS 22]
theorem admitsLieGroupStructure_circle : AdmitsLieGroupStructure Circle :=
  admitsLieGroupStructure_of_lieGroup (n := 1)

/-- The discrete group `ℤ` admits a Lie group structure. -/
@[category test, AMS 22]
theorem admitsLieGroupStructure_multiplicative_int :
    AdmitsLieGroupStructure (Multiplicative ℤ) :=
  admitsLieGroupStructure_of_discreteTopology

/-- **Hilbert–Smith conjecture**: every locally compact topological group acting continuously
and faithfully on a connected finite-dimensional topological manifold is a Lie group. -/
@[category research open, AMS 22 57 58]
theorem hilbert_smith_conjecture {X : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MulAction G X] [ContinuousSMul G X] [FaithfulSMul G X] :
    AdmitsLieGroupStructure G := by
  sorry

/-- The Hilbert–Smith conjecture holds for actions by isometries of a connected smooth Riemannian
manifold `X`: the isometry group of `X` is a Lie group by the Myers–Steenrod theorem, so `G` has
no small subgroups and is a Lie group by the Gleason–Montgomery–Zippin theorem.

Here `X` carries its Riemannian distance (`IsRiemannianManifold`), so the metric topology of `X`
is its manifold topology. -/
@[category research solved, AMS 22 53 57 58]
theorem hilbert_smith_conjecture.variants.riemannian {X : Type*} [EMetricSpace X]
    [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    [Bundle.RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : X ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) X]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MulAction G X] [ContinuousSMul G X] [FaithfulSMul G X]
    (hiso : ∀ g : G, Isometry (g • · : X → X)) :
    AdmitsLieGroupStructure G := by
  sorry

/-- **Pardon's theorem** (2013): the Hilbert–Smith conjecture holds for connected 3-manifolds,
see [Pardon 2013]. -/
@[category research solved, AMS 22 57 58]
theorem hilbert_smith_conjecture.variants.dimension_three {X : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MulAction G X] [ContinuousSMul G X] [FaithfulSMul G X] :
    AdmitsLieGroupStructure G := by
  sorry

/-- **p-adic formulation**: the p-adic integers `ℤ_[p]` cannot act continuously and faithfully
on a connected finite-dimensional topological manifold. This is equivalent to
`hilbert_smith_conjecture` by the Gleason–Yamabe theorem together with Newman's theorem on
periodic transformations of manifolds. -/
@[category research open, AMS 22 57 58]
theorem hilbert_smith_padic_formulation {X : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X] :
    ¬ FaithfulVAdd ℤ_[p] X := by
  sorry

/-- **Hilbert's fifth problem** (Gleason–Montgomery–Zippin, 1952): every Hausdorff topological
group modeled on a finite-dimensional Euclidean space is continuously isomorphic to a real-analytic
Lie group.

The input `ChartedSpace` supplies only a topological atlas. The compatible analytic atlas and
analytic group operations belong to the output `LieGroupPresentation`. -/
@[category research solved, AMS 22 57]
theorem hilbert_fifth_problem
    [IsTopologicalGroup G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] :
    Nonempty (LieGroupPresentation G n) := by
  sorry

end Hilbert5
