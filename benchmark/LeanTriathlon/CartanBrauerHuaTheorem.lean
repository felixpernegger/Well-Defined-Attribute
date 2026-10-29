/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/CartanBrauerHuaTheorem.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `CartanBrauerHuaTheorem`

Mirrored from `LiveLeanTriathlonSorry/CartanBrauerHuaTheorem/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Background

variable (D : Type*) [DivisionRing D]

section mathlib

variable {K : Type*} [DivisionRing K]

variable (K) in

@[well_defined]
def Subfield.center  : Subfield K where
  __ := Subring.center K
  inv_mem' x hx := by
    classical
    change _ ∈ Subring.center K at hx ⊢
    simp [Subring.mem_center_iff] at hx ⊢
    refine fun y ↦ if hx' : x = 0 then by simp [hx'] else ?_
    simp [mul_inv_eq_iff_eq_mul₀ hx', hx, ← mul_assoc, mul_inv_cancel₀ hx']

end mathlib

end Background

section Main

@[AMS 13]
theorem cartan_brauer_hua {D : Type*} [DivisionRing D] (K : Subfield D)
    (hK1 : ∀ x : D, x ≠ 0 → ∀ k ∈ K, x * k * x⁻¹ ∈ K) (hK2 : K ≠ ⊤) :
    K ≤ Subfield.center D := by sorry

#well_defined_obligations cartan_brauer_hua
attribute [well_defined] cartan_brauer_hua

end Main
