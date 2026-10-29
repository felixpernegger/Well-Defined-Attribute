/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/FareySequence.lean` by
-- `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `FareySequence`

Mirrored from `LiveLeanTriathlonSorry/FareySequence/All.lean` by `scripts/benchmark.py`,
then maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the
source and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Rat Set Filter

-- junk, benign: `n / d` is junk at `d = 0` (`d` ranges over `0, …, k`), but `n / 0 = 0` is in
-- the set anyway (as `0 / 1`). Reported at `farey_riemann_abs` in old.
@[well_defined]
def FareySet (k : ℕ) : Finset ℚ :=
  (Finset.range (k + 1)).biUnion
    (fun d => (((Finset.range (d+1)).image fun (n : ℕ) => (n : ℚ) / (d : ℚ))))

@[well_defined if [well_defined% (FareySet k)]
  by all_goals try wd_conds]
def FareyCard (k : ℕ) : ℕ :=
  (FareySet k).card

@[well_defined if [well_defined% (FareyCard k),
    well_defined% (FareySet k)]
  by all_goals try wd_conds]
def FareySequence (k : ℕ) (i : Fin (FareyCard k)) : ℚ :=
  ((FareySet k).sort (fun x y => x ≤ y)).getD i 0

@[well_defined if [well_defined% (FareyCard k),
    well_defined% (FareySequence k i),
    (↑(FareyCard k) : ℚ) - (1 : ℚ) ≠ (0 : ℚ)]
  by all_goals try wd_conds]
def FareyDifference (k : ℕ) (i : Fin (FareyCard k)) : ℚ :=
  let m := FareyCard k
  let f := FareySequence k i
  f - (i / (m - 1))

@[AMS 11]
theorem farey_riemann_abs :
    RiemannHypothesis ↔ ∀ r : ℝ,
      1 / 2 < r → (fun n ↦ ∑' i : Fin (FareyCard n), |FareyDifference n i|)
        =O[atTop] (fun n ↦ (↑n : ℝ) ^ r) := by sorry

-- not refactored: needs explicit default values (`n / d` at `d = 0` in `FareySet`, `i / (m - 1)`
-- at `m = 1` in `FareyDifference`); postponed.
-- junk, benign: `FareyDifference` divides by `FareyCard k - 1`, which is `0` for `k = 0`
-- (`FareySet 0 = {0}`); this does not matter for `=O[atTop]`. (The junk of `FareySet`, `n / 0`,
-- is reported at its definition.) The `tsum` over `Fin (FareyCard n)` is summable (finite).
#well_defined_obligations farey_riemann_abs
attribute [well_defined by all_goals try wd_eventually] farey_riemann_abs

end Main
