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

-- port: ported from `Archive/benchmark/FormalConjectures/Other/VCDimConvex.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# VCₙ dimension of convex sets in ℝⁿ, ℝⁿ⁺¹, ℝⁿ⁺²

In the literature it is known that every convex set in ℝ² has VC dimension at most 3,
and there exists a convex set in ℝ³ with infinite VC dimension (even more strongly,
which shatters an infinite set).

This file states that every convex set in ℝⁿ has finite VCₙ dimension, constructs a convex set in
ℝⁿ⁺² with infinite VCₙ dimension (even more strongly, which n-shatters an infinite set),
and conjectures that every convex set in ℝⁿ⁺¹ has finite VCₙ dimension.
-/

/-! Mirrored from `FormalConjectures/Other/VCDimConvex.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Other/RESULTS.md` for the triage. -/

open scoped EuclideanGeometry Pointwise

namespace VCDimConvex

/-  ### What's known in the literature -/

/-- Every convex set in $\mathbb R^2$ has VC dimension at most 3. -/
@[category research solved, AMS 5 52]
lemma hasAddVCDimAtMost_three_of_convex_r2 {C : Set ℝ²} (hC : Convex ℝ C) : HasAddVCDimAtMost C 3 :=
  sorry

#well_defined_obligations hasAddVCDimAtMost_three_of_convex_r2
attribute [well_defined] hasAddVCDimAtMost_three_of_convex_r2

/-- There exists a set in $\mathbb R^3$ shattering an infinite set. -/
@[category research solved, AMS 5 52]
lemma exists_infinite_convex_r3_shatters :
    ∃ A C : Set ℝ³, A.Infinite ∧ Convex ℝ C ∧ Shatters {t +ᵥ C | t : ℝ³} A := sorry

#well_defined_obligations exists_infinite_convex_r3_shatters
attribute [well_defined] exists_infinite_convex_r3_shatters

/-  ### What's not in the literature -/

/-- There exists a set of infinite $\mathrm{VC}_n$ dimension in $\mathbb R^{n + 2}$. -/
@[category research solved, AMS 5 52]
lemma exists_convex_rn_add_two_vc_n_forall_not_hasAddVCNDimAtMost (n : ℕ) :
    ∃ C : Set (Fin (n + 2) → ℝ), Convex ℝ C ∧ ∀ d, ¬ HasAddVCNDimAtMost C n d := sorry

#well_defined_obligations exists_convex_rn_add_two_vc_n_forall_not_hasAddVCNDimAtMost
attribute [well_defined] exists_convex_rn_add_two_vc_n_forall_not_hasAddVCNDimAtMost

/-  ### Conjectures -/

/-- Not every convex set in $\mathbb R^3$ has
$\mathrm{VC}_2$ dimension at most 1. -/
@[category research solved, AMS 5 52,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/vcdim-convex-counterexample/blob/ad7ffff1514843c886633f5408c6456dfb2e2a49/formal-conjectures-v4.27.0/VCDimConvexCounterexample.lean"]
lemma hasAddVCNDimAtMost_two_one_of_convex_r3 :
    ¬ ∀ {C : Set ℝ³} (hC : Convex ℝ C),
      HasAddVCNDimAtMost C 2 1 := sorry

#well_defined_obligations hasAddVCNDimAtMost_two_one_of_convex_r3
attribute [well_defined] hasAddVCNDimAtMost_two_one_of_convex_r3

/-- Every convex set in $\mathbb R^3$ has $\mathrm{VC}_2$ dimension at most 2. -/
@[category research open, AMS 5 52]
lemma hasAddVCNDimAtMost_two_two_of_convex_r3 {C : Set ℝ³} (hC : Convex ℝ C) :
    HasAddVCNDimAtMost C 2 2 := sorry

#well_defined_obligations hasAddVCNDimAtMost_two_two_of_convex_r3
attribute [well_defined] hasAddVCNDimAtMost_two_two_of_convex_r3

/-- For every $n \ge 1$ there exists some $d$ such that every convex set in $\mathbb R^{n + 1}$ has
$\mathrm{VC}_n$ dimension at most $d$. -/
@[category research open, AMS 5 52]
lemma exists_hasAddVCNDimAtMost_n_of_convex_rn_add_one (n : ℕ) (hn : 1 ≤ n) :
    ∃ d : ℕ, ∀ C : Set (Fin (n + 1) → ℝ), Convex ℝ C → HasAddVCNDimAtMost C n d := sorry

#well_defined_obligations exists_hasAddVCNDimAtMost_n_of_convex_rn_add_one
attribute [well_defined] exists_hasAddVCNDimAtMost_n_of_convex_rn_add_one

/-- Is it true that, for all $n$, every convex set in $\mathbb R^{n + 1}$ has
$\mathrm{VC}_n$ dimension at most 3? -/
@[category research open, AMS 5 52]
lemma hasAddVCNDimAtMost_n_two_of_convex_rn_add_one :
    answer(sorry) ↔ ∀ ⦃n : ℕ⦄, n ≠ 0 → ∀ ⦃C : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
      Convex ℝ C → HasAddVCNDimAtMost C n 3 := by
  sorry

#well_defined_obligations hasAddVCNDimAtMost_n_two_of_convex_rn_add_one
attribute [well_defined] hasAddVCNDimAtMost_n_two_of_convex_rn_add_one

end VCDimConvex
