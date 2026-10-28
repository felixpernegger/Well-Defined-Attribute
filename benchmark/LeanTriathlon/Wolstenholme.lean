/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/LeanTriathlon/Wolstenholme.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `Wolstenholme`

Mirrored from `LiveLeanTriathlonSorry/Wolstenholme/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Nat Finset BigOperators

namespace Wolstenholme

end Wolstenholme

@[AMS 11]
theorem wolstenholme {p : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) :
    (2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 3] := by sorry

#well_defined_obligations wolstenholme
attribute [well_defined] wolstenholme

end Main
