/-
Copyright (c) 2025 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.SimpleRing.Principal
import LiveLeanTriathlonSorry.Util.Attributes
import LiveLeanTriathlonSorry.Mathlib.Data.Multiset.Fintype
import WellDefinedBenchmark

/-! # LeanTriathlon: `GaussLucas`

Mirrored from `LiveLeanTriathlonSorry/GaussLucas/All.lean` by `old/scripts/leantriathlon.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Polynomial

@[AMS 30]
theorem Complex.mem_convexHull_roots_of_mem_derivative_roots (p : ℂ[X]) (z : ℂ)
    (z_mem_roots_p_derivative : z ∈ p.derivative.roots) :
    z ∈ convexHull ℝ (p.roots.toFinset : Set ℂ) := sorry

#well_defined_obligations Complex.mem_convexHull_roots_of_mem_derivative_roots
prove_well_defined Complex.mem_convexHull_roots_of_mem_derivative_roots

end Main
