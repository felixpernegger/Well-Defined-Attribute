/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/LeanTriathlon/KroneckerWeberTheorem.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `KroneckerWeberTheorem`

Mirrored from `LiveLeanTriathlonSorry/KroneckerWeberTheorem/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

@[AMS 11]
theorem KroneckerWeber (F : Type*) [Field F] [NumberField F] [IsAbelianGalois ℚ F] :
    ∃ n > 0,
      ∃ (K : Type*) (_ : Field K) (_ : Algebra ℚ K) (_ : Algebra F K) (_ : IsScalarTower ℚ F K),
        IsCyclotomicExtension {n} ℚ K := by sorry

#well_defined_obligations KroneckerWeber
attribute [well_defined] KroneckerWeber

end Main
