/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib.NumberTheory.Multiplicity
import Mathlib
import LiveLeanTriathlonSorry.Mathlib.Data.ZMod.Basic
import LiveLeanTriathlonSorry.Mathlib.RingTheory.Localization.Integer
import LiveLeanTriathlonSorry.Util.Attributes
import LiveLeanTriathlonSorry.Mathlib.Logic.IsEmpty
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/VonStaudtClausen.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `VonStaudtClausen`

Mirrored from `LiveLeanTriathlonSorry/VonStaudtClausen/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

@[AMS 11]
theorem von_staudt_clausen (n : ℕ) (hn : 1 ≤ n) :
    IsLocalization.IsInteger ℤ (bernoulli (2 * n) + ∑ j ∈ (Finset.range (2 * n + 1)).filter
    (fun j => (j + 1).Prime) , if j ∣ (2 * n) then (1 : ℚ) / (j+1) else 0) := by sorry

#well_defined_obligations von_staudt_clausen
attribute [well_defined] von_staudt_clausen

end Main
