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

-- port: ported from `Archive/benchmark/FormalConjectures/GreensOpenProblems/77.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Ben Green's Open Problem 77

*Reference:*
- [Ben Green's Open Problem 77](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.77)
-/

/-! Mirrored from `FormalConjectures/GreensOpenProblems/77.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/GreensOpenProblems/RESULTS.md` for the triage. -/

-- ported: inlined from `FormalConjectures/ErdosProblems/507.lean`, which the upstream file imports.

open Asymptotics Filter Topology
open scoped EuclideanGeometry

namespace Erdos507

/--
The minimum (unsigned) area of a triangle determined by three distinct points in a set `S`.
Collinear triples count with area `0`. `EuclideanGeometry.triangle_area` is a signed area, so the
absolute value is taken before the infimum.
-/
@[well_defined if [∀ (x : ℝ) (p : Fin (3 : ℕ) → ℝ^(2 : ℕ)), Function.Injective p → (∀ (i : Fin (3 : ℕ)), p i ∈ S) → nat_lit 0 < (3 : ℕ),
    ∀ (x : ℝ) (p : Fin (3 : ℕ) → ℝ^(2 : ℕ)), Function.Injective p → (∀ (i : Fin (3 : ℕ)), p i ∈ S) → nat_lit 1 < (3 : ℕ),
    ∀ (x : ℝ) (p : Fin (3 : ℕ) → ℝ^(2 : ℕ)), Function.Injective p → (∀ (i : Fin (3 : ℕ)), p i ∈ S) → nat_lit 2 < (3 : ℕ),
    Set.Nonempty (α := ℝ) {x : ℝ | ∃ (p : Fin (3 : ℕ) → ℝ^(2 : ℕ)) (_ : Function.Injective p) (_ : ∀ (i : Fin (3 : ℕ)), p i ∈ S), |EuclideanGeometry.triangle_area (p (0 : Fin (3 : ℕ))) (p (1 : Fin (3 : ℕ))) (p (2 : Fin (3 : ℕ)))| = x},
    BddBelow (α := ℝ) {x : ℝ | ∃ (p : Fin (3 : ℕ) → ℝ^(2 : ℕ)) (_ : Function.Injective p) (_ : ∀ (i : Fin (3 : ℕ)), p i ∈ S), |EuclideanGeometry.triangle_area (p (0 : Fin (3 : ℕ))) (p (1 : Fin (3 : ℕ))) (p (2 : Fin (3 : ℕ)))| = x}]
  by all_goals try wd_conds]
noncomputable def minTriangleArea (S : Finset ℝ²) : ℝ :=
  sInf {abs (EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)) |
    (p : Fin 3 → ℝ²) (_ : Function.Injective p) (_ : ∀ i, p i ∈ S)}

-- junk, benign: the checker asks for `minTriangleArea S` at every `S` (a function argument of the
-- image), junk `sInf ∅` for `S` with fewer than three points; the image only uses non-collinear
-- `S`, where it is defined (old: reported at `green_77`, which still fails for its own junk). The
-- `BddBelow` part (areas are `≥ 0`) is proved.
/--
$\alpha(n)$ is the supremum of `minTriangleArea S` over all sets `S` of $n$ points in the unit disk.
-/
@[well_defined if [(minTriangleArea '' {S : Finset (ℝ^(2 : ℕ)) | S.card = n ∧ (↑S : Set (ℝ^(2 : ℕ))) ⊆ Metric.closedBall (0 : ℝ^(2 : ℕ)) (1 : ℝ) ∧ ¬Collinear ℝ (↑S : Set (ℝ^(2 : ℕ)))}).Nonempty,
    BddAbove (minTriangleArea '' {S : Finset (ℝ^(2 : ℕ)) | S.card = n ∧ (↑S : Set (ℝ^(2 : ℕ))) ⊆ Metric.closedBall (0 : ℝ^(2 : ℕ)) (1 : ℝ) ∧ ¬Collinear ℝ (↑S : Set (ℝ^(2 : ℕ)))})]
  by all_goals try first
    | wd_conds
    | exact ⟨0, by rintro _ ⟨p, -, -, rfl⟩; exact abs_nonneg _⟩]
noncomputable def α (n : ℕ) : ℝ :=
  sSup (minTriangleArea '' { S : Finset ℝ² |
    S.card = n ∧ ↑S ⊆ Metric.closedBall (0 : ℝ²) 1 ∧ ¬ Collinear ℝ (S : Set ℝ²) })

/--
Current best lower bound [KPS82].
-/
@[well_defined if [(0 : ℝ) < (↑n : ℝ),
    HPow.hPow (α := ℝ) (↑n : ℝ) (2 : ℕ) ≠ (0 : ℝ)]
  by all_goals try wd_conds]
noncomputable def lowerBest (n : ℕ) : ℝ := Real.log n / (n : ℝ) ^ 2

/--
The "Barrier" function: n^(-7/6) used for the best upper bound [CPZ24].
-/
@[well_defined if [(0 : ℝ) ≤ (↑n : ℝ),
    (↑n : ℝ) = (0 : ℝ) → (6 : ℝ) ≠ (0 : ℝ),
    (↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (7 / 6 : ℝ),
    HPow.hPow (α := ℝ) (↑n : ℝ) (7 / 6 : ℝ) ≠ (0 : ℝ)]
  by all_goals try wd_conds]
noncomputable def upperBarrier (n : ℕ) : ℝ := 1 / (n : ℝ) ^ ((7 : ℝ) / 6)

/--
Let $\alpha(n)$ be such that every set of $n$ points in the unit disk contains three points which
determine a triangle of area at most $\alpha(n)$. Estimate $\alpha(n)$.
-/
@[category research open, AMS 51]
theorem erdos_507.equivalent:
    α ~[atTop] (answer(sorry) : ℕ → ℝ) := by
  sorry

/--
Estimate a lower bound for$\alpha(n)$.
-/
@[category research open, AMS 51]
theorem erdos_507.lower:
    let ans := (answer(sorry) : ℕ → ℝ)
    (lowerBest =o[atTop] ans) ∧ (ans ≪ α) := by
  sorry

/--
Estimate an upper bound for$\alpha(n)$.
-/
@[category research open, AMS 51]
theorem erdos_507.upper:
    let ans := (answer(sorry) : ℕ → ℝ)
    (α ≪ ans) ∧ (ans =o[atTop] upperBarrier) := by
  sorry

/--
It is trivial that $\alpha(n) \ll 1/n$.
-/
@[category research solved, AMS 51]
theorem erdos_507.variants.upper_trivial : α ≪ (fun n ↦ 1 / (n : ℝ)) := by
  sorry

/--
Erdős observed that $\alpha(n) \gg 1/n^2$.
-/
@[category research solved, AMS 51]
theorem erdos_507.variants.lower_erdos : α ≫ (fun n ↦ 1 / (n : ℝ) ^ 2) := by
  sorry

/--
Current best lower bound [KPS82].
-/
@[category research solved, AMS 51]
theorem erdos_507.variants.lower_kps82 : lowerBest ≪ α := by
  sorry

/--
Current best upper bound [CPZ24]: $\alpha(n) \ll n^{-7/6 + o(1)}$.
-/
@[category research solved, AMS 51]
theorem erdos_507.variants.upper_cpz24 :
    ∃ (o : ℕ → ℝ), Tendsto o atTop (𝓝 0) ∧
    α ≪ (fun n ↦ upperBarrier n * (n : ℝ) ^ o n) := by
  sorry

end Erdos507

open Erdos507 Filter Topology

namespace Green77

/--
Given $n$ points in the unit disc, must there be a triangle of area at most $n^{-2+o(1)}$
determined by them?
-/
@[category research open, AMS 5 52]
theorem green_77 :
    answer(sorry) ↔
    ∃ (o : ℕ → ℝ), Tendsto o atTop (𝓝 0) ∧
      α ≪ fun n ↦ n ^ (-2 + o n) := by
  sorry

-- junk, benign: `α n` is the junk `sSup ∅ = 0` for `n ≤ 2` (no `n` points are non-collinear), and
-- `n ^ (-2 + o n)` is junk at `n = 0`; `≪` does not see small `n`. The checker also asks for
-- `minTriangleArea S` at every `S` (a function argument of the image), junk `sInf ∅` for `S` with
-- fewer than three points; the image only uses non-collinear `S`, where it is defined. For `n ≥ 3`,
-- `α n` is a `sSup` of a nonempty set bounded by the area of the disc.
#well_defined_obligations green_77
attribute [well_defined by all_goals try wd_eventually] green_77

end Green77
