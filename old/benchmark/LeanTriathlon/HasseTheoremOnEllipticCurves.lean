/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmark

/-! # LeanTriathlon: `HasseTheoremOnEllipticCurves`

Mirrored from `LiveLeanTriathlonSorry/HasseTheoremOnEllipticCurves/All.lean` by `old/scripts/leantriathlon.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

@[AMS 11]
theorem HasseBound (F : Type*) [Finite F] [Field F] (E : WeierstrassCurve.Affine F) :
    abs ((Nat.card <| E.Point : ℝ) - (Nat.card F + 1)) ≤ 2 * Real.sqrt (Nat.card F) := sorry

#well_defined_obligations HasseBound
prove_well_defined HasseBound

end Main
