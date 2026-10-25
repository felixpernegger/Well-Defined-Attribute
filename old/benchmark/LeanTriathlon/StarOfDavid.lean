/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmark

/-! # LeanTriathlon: `StarOfDavid`

Mirrored from `LiveLeanTriathlonSorry/StarOfDavid/All.lean` by `old/scripts/leantriathlon.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Nat

@[AMS 05]
theorem starofdavid (n k : ℕ) :
    (((n - 1).choose (k - 1)).gcd (n.choose (k + 1))).gcd ((n + 1).choose k)
    = (((n - 1).choose k).gcd (n.choose (k - 1))).gcd ((n + 1).choose (k + 1)) := by sorry

-- junk, benign: `n - 1` and `k - 1` truncate at `n = 0`, `k = 0` (the `k` obligation is the same
-- proposition, merged). The identity still holds there: `decide` checks it for `n, k < 12`.
#well_defined_obligations starofdavid
prove_well_defined starofdavid

end Main
