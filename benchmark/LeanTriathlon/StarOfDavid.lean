/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/StarOfDavid.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `StarOfDavid`

Mirrored from `LiveLeanTriathlonSorry/StarOfDavid/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Nat

@[AMS 05]
theorem starofdavid (n k : ℕ) :
    (((n - 1).choose (k - 1)).gcd (n.choose (k + 1))).gcd ((n + 1).choose k)
    = (((n - 1).choose k).gcd (n.choose (k - 1))).gcd ((n + 1).choose (k + 1)) := by sorry

-- refactored: see `starofdavid.refactored` (certified) and `starofdavid.iff_refactored`.
-- junk, benign: `n - 1` and `k - 1` truncate at `n = 0`, `k = 0` (the `k` obligation is the same
-- proposition, merged). The identity still holds there: `decide` checks it for `n, k < 12`.
#well_defined_obligations starofdavid
attribute [well_defined] starofdavid


/-- `starofdavid` without junk values: `n + 1`, `k + 1` in place of `n`, `k`, so no subtraction
is left. Equivalent to `starofdavid` (`starofdavid.iff_refactored`): at `n = 0` or `k = 0` the
truncated identity holds anyway. -/
theorem starofdavid.refactored (n k : ℕ) :
    ((n.choose k).gcd ((n + 1).choose (k + 2))).gcd ((n + 2).choose (k + 1))
    = ((n.choose (k + 1)).gcd ((n + 1).choose k)).gcd ((n + 2).choose (k + 2)) := by sorry

#well_defined_obligations starofdavid.refactored
attribute [well_defined] starofdavid.refactored

theorem starofdavid.iff_refactored : type_of% starofdavid ↔ type_of% starofdavid.refactored := by
  constructor
  · intro H n k
    simpa using H (n + 1) (k + 1)
  · intro H n k
    rcases k with _ | k
    · simp
    rcases n with _ | n
    · rcases k with _ | k
      · simp
      · simp [Nat.choose_eq_zero_of_lt (show 1 < k + 1 + 1 by omega),
          Nat.choose_eq_zero_of_lt (show 1 < k + 1 + 1 + 1 by omega)]
    · simpa using H n k

end Main
