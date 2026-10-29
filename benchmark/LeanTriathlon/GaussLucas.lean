/-
Copyright (c) 2025 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.SimpleRing.Principal
public import LiveLeanTriathlonSorry.Util.Attributes
public import LiveLeanTriathlonSorry.Mathlib.Data.Multiset.Fintype
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/GaussLucas.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `GaussLucas`

Mirrored from `LiveLeanTriathlonSorry/GaussLucas/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Polynomial

@[AMS 30]
theorem Complex.mem_convexHull_roots_of_mem_derivative_roots (p : ℂ[X]) (z : ℂ)
    (z_mem_roots_p_derivative : z ∈ p.derivative.roots) :
    z ∈ convexHull ℝ (p.roots.toFinset : Set ℂ) := sorry

-- refactored: see `Complex.mem_convexHull_roots_of_mem_derivative_roots.refactored` (certified) and
-- `Complex.mem_convexHull_roots_of_mem_derivative_roots.iff_refactored`.
-- junk, benign: for constant `p`, `derivative p = 0` and `roots 0 = ∅`, so the hypothesis is false.
-- The junk value excludes constant `p`, for which the claim would fail (every `z` is a root of
-- `0`); the informal statement presupposes `p` non-constant. `p ≠ 0` follows from the hypothesis.
#well_defined_obligations Complex.mem_convexHull_roots_of_mem_derivative_roots
attribute [well_defined by
  all_goals try (rintro rfl; simp at z_mem_roots_p_derivative)
  ] Complex.mem_convexHull_roots_of_mem_derivative_roots


/-- `Complex.mem_convexHull_roots_of_mem_derivative_roots` without junk values: `derivative p ≠ 0`
is a hypothesis before the roots of `derivative p` are taken. Equivalent to the original
(`….iff_refactored`). -/
theorem Complex.mem_convexHull_roots_of_mem_derivative_roots.refactored (p : ℂ[X]) (z : ℂ)
    (hp : p.derivative ≠ 0) (z_mem_roots_p_derivative : z ∈ p.derivative.roots) :
    z ∈ convexHull ℝ (p.roots.toFinset : Set ℂ) := sorry

#well_defined_obligations Complex.mem_convexHull_roots_of_mem_derivative_roots.refactored
attribute [well_defined by
  all_goals try (rintro rfl; simp_all)
  ] Complex.mem_convexHull_roots_of_mem_derivative_roots.refactored

theorem Complex.mem_convexHull_roots_of_mem_derivative_roots.iff_refactored :
    type_of% Complex.mem_convexHull_roots_of_mem_derivative_roots ↔
      type_of% Complex.mem_convexHull_roots_of_mem_derivative_roots.refactored := by
  refine ⟨fun h p z _ hz => h p z hz, fun h p z hz => h p z ?_ hz⟩
  rintro hp
  simp [hp] at hz

end Main
