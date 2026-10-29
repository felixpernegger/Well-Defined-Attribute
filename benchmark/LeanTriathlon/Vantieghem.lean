/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/Vantieghem.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `Vantieghem`

Mirrored from `LiveLeanTriathlonSorry/Vantieghem/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

universe u

open Nat Finset BigOperators

namespace Vantieghem

section Forward

end Forward

section Backward

end Backward

end Vantieghem

@[AMS 11]
theorem vantieghem {n : ℕ} (hn : 3 ≤ n) :
    n.Prime ↔ (∏ k ∈ Finset.Ico 1 n, (2 ^ k - 1)) ≡ n [MOD (2 ^ n - 1)] := sorry

#well_defined_obligations vantieghem
attribute [well_defined] vantieghem

end Main
