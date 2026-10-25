/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmark

/-! # LeanTriathlon: `NagellLutzTheorem`

Mirrored from `LiveLeanTriathlonSorry/NagellLutzTheorem/All.lean` by `old/scripts/leantriathlon.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

-- Needed for def

@[AMS 14]
theorem NagellLutz1 {E : WeierstrassCurve.Affine ℚ}
    (h1 : E.IsIntegral ℤ) (h2 : E.Δ ≠ 0) {x y : ℚ} (h : E.Nonsingular x y)
    (hx : 0 < addOrderOf (WeierstrassCurve.Affine.Point.some x y h)) :
    x ∈ (algebraMap ℤ ℚ).range ∧ y ∈ (algebraMap ℤ ℚ).range := sorry

-- self-guarding: `addOrderOf P` (junk `0` for infinite order) is guarded by `hx : 0 < addOrderOf P`,
-- which is Mathlib's way to say that `P` has finite order (`addOrderOf_pos_iff`).
#well_defined_obligations NagellLutz1
prove_well_defined NagellLutz1

@[AMS 14]
theorem NagellLutz2 {E : WeierstrassCurve.Affine ℚ}
    (h1 : E.IsIntegral ℤ)
    (h2 : E.Δ ≠ 0) {x y : ℚ} (h : E.Nonsingular x y)
    (hx : 0 < addOrderOf (WeierstrassCurve.Affine.Point.some x y h)) :
    (y = 0 ∧ addOrderOf (WeierstrassCurve.Affine.Point.some x y h) = 2) ∨
    (NagellLutz1 h1 h2 h hx).2.choose ^ 2 ∣ (E.Δ_integral_of_isIntegral ℤ).choose := sorry

-- self-guarding: `addOrderOf P` (junk `0` for infinite order) is guarded by `hx : 0 < addOrderOf P`,
-- which is Mathlib's way to say that `P` has finite order (`addOrderOf_pos_iff`).
#well_defined_obligations NagellLutz2
prove_well_defined NagellLutz2 by
  all_goals try exact addOrderOf_pos_iff.mp hx

end Main
