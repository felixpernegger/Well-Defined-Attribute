/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/KrullSeparationLemma.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `KrullSeparationLemma`

Mirrored from `LiveLeanTriathlonSorry/KrullSeparationLemma/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Ideal

universe u

@[AMS 13]
theorem krull_separation {R : Type u} [CommRing R] {M : Submonoid R} {I : Ideal R}
    (h : M.carrier ∩ I.carrier = ∅) :
    ∃ P : Ideal R, IsPrime P ∧ M.carrier ∩ P.carrier = ∅ ∧ I ≤ P := sorry

#well_defined_obligations krull_separation
attribute [well_defined] krull_separation

end Main
