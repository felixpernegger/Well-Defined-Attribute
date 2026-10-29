/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/NagellLutzTheorem.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `NagellLutzTheorem`

Mirrored from `LiveLeanTriathlonSorry/NagellLutzTheorem/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

-- Needed for def

@[AMS 14]
theorem NagellLutz1 {E : WeierstrassCurve.Affine ℚ}
    (h1 : E.IsIntegral ℤ) (h2 : E.Δ ≠ 0) {x y : ℚ} (h : E.Nonsingular x y)
    (hx : 0 < addOrderOf (WeierstrassCurve.Affine.Point.some x y h)) :
    x ∈ (algebraMap ℤ ℚ).range ∧ y ∈ (algebraMap ℤ ℚ).range := sorry

-- refactored: see `NagellLutz1.refactored` (certified) and `NagellLutz1.iff_refactored`.
-- self-guarding: `addOrderOf P` (junk `0` for infinite order) is guarded by `hx : 0 < addOrderOf P`,
-- which is Mathlib's way to say that `P` has finite order (`addOrderOf_pos_iff`).
#well_defined_obligations NagellLutz1
attribute [well_defined] NagellLutz1

@[AMS 14]
theorem NagellLutz2 {E : WeierstrassCurve.Affine ℚ}
    (h1 : E.IsIntegral ℤ)
    (h2 : E.Δ ≠ 0) {x y : ℚ} (h : E.Nonsingular x y)
    (hx : 0 < addOrderOf (WeierstrassCurve.Affine.Point.some x y h)) :
    (y = 0 ∧ addOrderOf (WeierstrassCurve.Affine.Point.some x y h) = 2) ∨
    (NagellLutz1 h1 h2 h hx).2.choose ^ 2 ∣ (E.Δ_integral_of_isIntegral ℤ).choose := sorry

-- refactored: see `NagellLutz2.refactored` (certified) and `NagellLutz2.iff_refactored`.
-- self-guarding: `addOrderOf P` (junk `0` for infinite order) is guarded by `hx : 0 < addOrderOf P`,
-- which is Mathlib's way to say that `P` has finite order (`addOrderOf_pos_iff`).
#well_defined_obligations NagellLutz2
attribute [well_defined by
  all_goals try exact addOrderOf_pos_iff.mp hx
  ] NagellLutz2


/-- `NagellLutz1` without junk values: `hx : IsOfFinAddOrder P` instead of `0 < addOrderOf P`.
Equivalent to `NagellLutz1` (`NagellLutz1.iff_refactored`). -/
theorem NagellLutz1.refactored {E : WeierstrassCurve.Affine ℚ}
    (h1 : E.IsIntegral ℤ) (h2 : E.Δ ≠ 0) {x y : ℚ} (h : E.Nonsingular x y)
    (hx : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x y h)) :
    x ∈ (algebraMap ℤ ℚ).range ∧ y ∈ (algebraMap ℤ ℚ).range := sorry

#well_defined_obligations NagellLutz1.refactored
attribute [well_defined] NagellLutz1.refactored

theorem NagellLutz1.iff_refactored : type_of% @NagellLutz1 ↔ type_of% @NagellLutz1.refactored :=
  ⟨fun H _ h1 h2 _ _ h hx => H h1 h2 h (addOrderOf_pos_iff.mpr hx),
    fun H _ h1 h2 _ _ h hx => H h1 h2 h (addOrderOf_pos_iff.mp hx)⟩

/-- `NagellLutz2` without junk values: `hx : IsOfFinAddOrder P`, and the integral `y` is taken
from `NagellLutz1.refactored`. Equivalent to `NagellLutz2` (`NagellLutz2.iff_refactored`; both
statements mention the proofs of `NagellLutz1`, resp. `NagellLutz1.refactored`, which are
sorried, so the equivalence depends on `sorryAx` through its statement only). -/
theorem NagellLutz2.refactored {E : WeierstrassCurve.Affine ℚ}
    (h1 : E.IsIntegral ℤ)
    (h2 : E.Δ ≠ 0) {x y : ℚ} (h : E.Nonsingular x y)
    (hx : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x y h)) :
    (y = 0 ∧ addOrderOf (WeierstrassCurve.Affine.Point.some x y h) = 2) ∨
    (NagellLutz1.refactored h1 h2 h hx).2.choose ^ 2 ∣ (E.Δ_integral_of_isIntegral ℤ).choose := sorry

#well_defined_obligations NagellLutz2.refactored
attribute [well_defined] NagellLutz2.refactored

theorem NagellLutz2.iff_refactored : type_of% @NagellLutz2 ↔ type_of% @NagellLutz2.refactored :=
  ⟨fun H _ h1 h2 _ _ h hx => H h1 h2 h (addOrderOf_pos_iff.mpr hx),
    fun H _ h1 h2 _ _ h hx => H h1 h2 h (addOrderOf_pos_iff.mp hx)⟩

end Main
