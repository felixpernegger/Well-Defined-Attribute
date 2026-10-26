/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.NormNum
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/ValuationRingInterSubfield.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `ValuationRingInterSubfield`

Mirrored from `LiveLeanTriathlonSorry/ValuationRingInterSubfield/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Subring Subfield

variable {L : Type*} [Field L]

@[AMS 13]
theorem ValuationRing.inter_subfield
    (B : Subring L) [ValuationRing B] (K : Subfield L) :
    ValuationRing ↥(K.toSubring ⊓ B) := by sorry

#well_defined_obligations ValuationRing.inter_subfield
attribute [well_defined] ValuationRing.inter_subfield

end Main
