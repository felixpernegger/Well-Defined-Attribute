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

-- port: ported from `Archive/benchmark/FormalConjectures/Millennium/Poincare.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-! # The Poincaré Conjecture

References:
- [Miln2022](https://www.claymath.org/wp-content/uploads/2022/06/poincare.pdf)
- [Wang2017](https://annals.math.princeton.edu/2017/186-2/p03).
- [mo296171](https://mathoverflow.net/questions/296171/unique-smooth-structure-on-3-manifolds)
- [mathlib4](https://github.com/leanprover-community/mathlib4)

The formalisations in this file are based on the ones written by Junyan Xu in Mathlib4.
-/

/-! Mirrored from `FormalConjectures/Millennium/Poincare.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Millennium/RESULTS.md` for the triage. -/

universe u

namespace PoincareConjecture

open scoped Manifold ContDiff EuclideanGeometry ContinuousMap

local macro:max "𝕊" noWs n:superscript(term) : term =>
  `(Metric.sphere (0 : EuclideanSpace ℝ (Fin ($(⟨n.raw[0]⟩) + 1))) 1)

/-- The predicate that the generalized Poincaré conjecture holds in dimension $n$, i.e. that
any $n$-dimensional manifold that is homotopy equivalent to the sphere is in fact homeomorphic
to the sphere. -/
@[well_defined]
def ConjectureFor (n : ℕ) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^n) M], M ≃ₕ 𝕊ⁿ → Nonempty (M ≃ₜ 𝕊ⁿ)

/--
The Millennium Problem, solved by Grigori Perelman in 2003: the Poincaré Conjecture holds.
-/
@[category research solved, AMS 54 57]
theorem poincare_conjecture : ConjectureFor 3 := by
  sorry

#well_defined_obligations poincare_conjecture
attribute [well_defined] poincare_conjecture

/--
The Generalized Poincaré Conjecture holds for surfaces.
-/
@[category textbook, AMS 54 57]
theorem poincare_conjecture.variants.dimension_two : ConjectureFor 2 := by
  sorry

#well_defined_obligations poincare_conjecture.variants.dimension_two
attribute [well_defined] poincare_conjecture.variants.dimension_two

/--
The Generalized Poincaré Conjecture holds for dimensions at least 5.
-/
@[category textbook, AMS 54 57]
theorem poincare_conjecture.variants.dimension_ge_five (n : ℕ) (hn : 5 ≤ n) : ConjectureFor n := by
  sorry

#well_defined_obligations poincare_conjecture.variants.dimension_ge_five
attribute [well_defined] poincare_conjecture.variants.dimension_ge_five

/--
The Generalized Poincaré Conjecture holds in dimension 4.
-/
@[category textbook, AMS 54 57]
theorem poincare_conjecture.variants.dimension_four : ConjectureFor 4 := by
  sorry

#well_defined_obligations poincare_conjecture.variants.dimension_four
attribute [well_defined] poincare_conjecture.variants.dimension_four

/-- The predicate that the smooth Poincaré conjecture holds in dimension $n$, i.e. that any
smooth $n$-dimensional manifold that is homotopy equivalent to the sphere is in fact diffeomorphic
to the sphere. As in `ConjectureFor`, the manifold must be Hausdorff: `ChartedSpace` and
`IsManifold` do not imply this, and in every positive dimension there is a non-Hausdorff smooth
manifold that is homotopy equivalent to the sphere. -/
@[well_defined]
def SmoothConjectureFor (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^n) M]
    [IsManifold (𝓡 n) ∞ M], M ≃ₕ 𝕊ⁿ → Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝕊ⁿ)

/-- A reformulation of the Millennium Problem in terms of smooth 3-folds. -/
@[category textbook, AMS 54 57]
theorem poincare_conjecture.variants.smooth_for_three : SmoothConjectureFor 3 := by
  sorry

#well_defined_obligations poincare_conjecture.variants.smooth_for_three
attribute [well_defined] poincare_conjecture.variants.smooth_for_three

/-- The smooth formulation of the Millennium Problem implies the general case. This follows from
the fact that every topological 3-fold admits a smooth structure [mo296171]. -/
@[category textbook, AMS 54 57]
theorem poincare_conjecture.variants.smooth_implication (H : SmoothConjectureFor 3) :
    ConjectureFor 3 := by
  sorry

#well_defined_obligations poincare_conjecture.variants.smooth_implication
attribute [well_defined] poincare_conjecture.variants.smooth_implication

/-- The values at which the smooth version of the conjecture is known to hold. -/
@[well_defined]
def SmoothTrueValues : Set ℕ := {1, 2, 3, 5, 6, 12, 56, 61}

/-- The smooth version of the Poincaré conjecture is known to hold in dimensions
$1, 2, 3, 5, 6, 12, 56, 61$. See [Wang2017]. -/
@[category research solved, AMS 54 57]
theorem poincare_conjecture.variants.smooth_known_cases (n : ℕ) (hn : n ∈ SmoothTrueValues) :
    SmoothConjectureFor n := by
  sorry

#well_defined_obligations poincare_conjecture.variants.smooth_known_cases
attribute [well_defined] poincare_conjecture.variants.smooth_known_cases

/-- The four dimensional case of the smooth version of the conjecture is still open.
See [Wang2017]. -/
@[category research open, AMS 54 57]
theorem poincare_conjecture.variants.smooth_dimension_four : SmoothConjectureFor 4 := by
  sorry

#well_defined_obligations poincare_conjecture.variants.smooth_dimension_four
attribute [well_defined] poincare_conjecture.variants.smooth_dimension_four

/-- It is conjectured that the only values of $n > 4$ for which the smooth version of the
conjecture holds are $n = 5, 6, 12, 56, 61$. See Conjecture 1.17 in [Wang2017]. -/
@[category research open, AMS 54 57]
theorem poincare_conjecture.variants.smooth_other_cases (n : ℕ) (hn : n > 4)
    (hn' : n ∉ SmoothTrueValues) : ¬ SmoothConjectureFor n := by
  sorry

#well_defined_obligations poincare_conjecture.variants.smooth_other_cases
attribute [well_defined] poincare_conjecture.variants.smooth_other_cases

end PoincareConjecture
