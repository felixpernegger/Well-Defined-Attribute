/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Ideal.IsPrincipal
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/LeanTriathlon/PicardGroupUfd.lean` by
-- `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `PicardGroupUfd`

Mirrored from `LiveLeanTriathlonSorry/PicardGroupUfd/All.lean` by `Archive/scripts/benchmark.py`,
then maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the
source and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open CommRing Module

universe u

@[stacks 0BDA, AMS 13]
instance CommRing.Pic.instSubsingletonOfUFD
    (R : Type u) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] :
    Subsingleton (Pic R) := by sorry

#well_defined_obligations CommRing.Pic.instSubsingletonOfUFD
attribute [well_defined] CommRing.Pic.instSubsingletonOfUFD

end Main
