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
import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/507.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 507

*References:*
- [erdosproblems.com/507](https://www.erdosproblems.com/507)
- [CPZ23] Cohen, Alex, Cosmin Pohoata, and Dmitrii Zakharov. "A new upper bound for the Heilbronn
  triangle problem." arXiv preprint arXiv:2305.18253 (2023).
- [CPZ24] Cohen, Alex, Cosmin Pohoata, and Dmitrii Zakharov. "Lower bounds for incidences."
  Inventiones mathematicae (2025): 1-74.
- [KPS82] Komlós, János, János Pintz, and Endre Szemerédi. "A lower bound for Heilbronn's problem."
  Journal of the London Mathematical Society 2.1 (1982): 13-24.
- [KPS81] Komlós, János, János Pintz, and Endre Szemerédi. "On Heilbronn's triangle problem."
  Journal of the London Mathematical Society 2.3 (1981): 385-396.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/507.lean` (formal-conjectures) by
`scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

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

-- junk, benign: `minTriangleArea S` is junk (`sInf ∅ = 0`) for `#S < 3`, but the image only applies
-- it to non-collinear `S`, which have at least `3` points (the obligation is restricted to them
-- through the tag of `''`, but not discharged automatically; old verdict of `erdos_507.lower`,
-- `erdos_507.upper`: junk only at single values, invisible to `=o[atTop]` and `≪`). `BddBelow`
-- (areas are `≥ 0`) is proved.
/--
$\alpha(n)$ is the supremum of `minTriangleArea S` over all sets `S` of $n$ points in the unit disk.
-/
@[well_defined if [(Erdos507.minTriangleArea '' {S : Finset (ℝ^(2 : ℕ)) | S.card = n ∧ (↑S : Set (ℝ^(2 : ℕ))) ⊆ Metric.closedBall (0 : ℝ^(2 : ℕ)) (1 : ℝ) ∧ ¬Collinear ℝ (↑S : Set (ℝ^(2 : ℕ)))}).Nonempty,
    BddAbove (Erdos507.minTriangleArea '' {S : Finset (ℝ^(2 : ℕ)) | S.card = n ∧ (↑S : Set (ℝ^(2 : ℕ))) ⊆ Metric.closedBall (0 : ℝ^(2 : ℕ)) (1 : ℝ) ∧ ¬Collinear ℝ (↑S : Set (ℝ^(2 : ℕ)))})]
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

#well_defined_obligations erdos_507.equivalent
attribute [well_defined by all_goals try wd_eventually] erdos_507.equivalent

/--
Estimate a lower bound for$\alpha(n)$.
-/
@[category research open, AMS 51]
theorem erdos_507.lower:
    let ans := (answer(sorry) : ℕ → ℝ)
    (lowerBest =o[atTop] ans) ∧ (ans ≪ α) := by
  sorry

-- junk, benign: `lowerBest 0 = log 0 / 0`, `α n = sSup ∅ = 0` for `n < 3` (no non-collinear `S`),
-- `minTriangleArea S` junk for `#S < 3`: single values, invisible to `=o[atTop]` and `≪`. (`BddAbove`
-- of `α`'s set is true, areas in the unit disc being `≤ π`, but not proved.)
#well_defined_obligations erdos_507.lower
attribute [well_defined by
  all_goals try wd_eventually
  wd_pointwise
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals try exact ⟨0, by rintro _ ⟨p, -, -, rfl⟩; exact abs_nonneg _⟩
  ] erdos_507.lower

/--
Estimate an upper bound for$\alpha(n)$.
-/
@[category research open, AMS 51]
theorem erdos_507.upper:
    let ans := (answer(sorry) : ℕ → ℝ)
    (α ≪ ans) ∧ (ans =o[atTop] upperBarrier) := by
  sorry

-- junk, benign: as `erdos_507.lower`; also `upperBarrier 0 = 1 / 0 ^ (7 / 6) = 0`.
#well_defined_obligations erdos_507.upper
attribute [well_defined by
  all_goals try wd_eventually
  wd_pointwise
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals try exact ⟨0, by rintro _ ⟨p, -, -, rfl⟩; exact abs_nonneg _⟩
  ] erdos_507.upper

/--
It is trivial that $\alpha(n) \ll 1/n$.
-/
@[category research solved, AMS 51]
theorem erdos_507.variants.upper_trivial : α ≪ (fun n ↦ 1 / (n : ℝ)) := by
  sorry

#well_defined_obligations erdos_507.variants.upper_trivial
attribute [well_defined by all_goals try wd_eventually] erdos_507.variants.upper_trivial

/--
Erdős observed that $\alpha(n) \gg 1/n^2$.
-/
@[category research solved, AMS 51]
theorem erdos_507.variants.lower_erdos : α ≫ (fun n ↦ 1 / (n : ℝ) ^ 2) := by
  sorry

#well_defined_obligations erdos_507.variants.lower_erdos
attribute [well_defined by all_goals try wd_eventually] erdos_507.variants.lower_erdos

/--
Current best lower bound [KPS82].
-/
@[category research solved, AMS 51]
theorem erdos_507.variants.lower_kps82 : lowerBest ≪ α := by
  sorry

#well_defined_obligations erdos_507.variants.lower_kps82
attribute [well_defined by all_goals try wd_eventually] erdos_507.variants.lower_kps82

/--
Current best upper bound [CPZ24]: $\alpha(n) \ll n^{-7/6 + o(1)}$.
-/
@[category research solved, AMS 51]
theorem erdos_507.variants.upper_cpz24 :
    ∃ (o : ℕ → ℝ), Tendsto o atTop (𝓝 0) ∧
    α ≪ (fun n ↦ upperBarrier n * (n : ℝ) ^ o n) := by
  sorry

#well_defined_obligations erdos_507.variants.upper_cpz24
attribute [well_defined by all_goals try wd_eventually] erdos_507.variants.upper_cpz24

end Erdos507
