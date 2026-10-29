/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/HasseTheoremOnEllipticCurves.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `HasseTheoremOnEllipticCurves`

Mirrored from `LiveLeanTriathlonSorry/HasseTheoremOnEllipticCurves/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

@[AMS 11]
theorem HasseBound (F : Type*) [Finite F] [Field F] (E : WeierstrassCurve.Affine F) :
    abs ((Nat.card <| E.Point : ℝ) - (Nat.card F + 1)) ≤ 2 * Real.sqrt (Nat.card F) := sorry

#well_defined_obligations HasseBound
attribute [well_defined by
  -- A point is `0` or a pair `(x, y)` of a finite field.
  refine Finite.of_injective (β := Option (F × F))
    (fun P => match P with
      | .zero => none
      | .some (x := x) (y := y) _ => some (x, y)) ?_
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hPQ <;> simp_all
  ] HasseBound

end Main
