/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/KaplanskyTheoremOnQuadraticForms.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `KaplanskyTheoremOnQuadraticForms`

Mirrored from `LiveLeanTriathlonSorry/KaplanskyTheoremOnQuadraticForms/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Nat

@[AMS 11]
theorem kaplansky_two {p : ℕ} (hp : p.Prime) (hp' : p ≡ 9 [MOD 16]) :
    ∃! t, (t = 32 ∨ t = 64) ∧ ∃ x y : ℕ, p = x ^ 2 + t * y ^ 2 := by sorry

#well_defined_obligations kaplansky_two
attribute [well_defined] kaplansky_two

end Main
