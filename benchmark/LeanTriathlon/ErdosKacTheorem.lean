/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/ErdosKacTheorem.lean` by
-- `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `ErdosKacTheorem`

Mirrored from `LiveLeanTriathlonSorry/ErdosKacTheorem/All.lean` by `scripts/benchmark.py`,
then maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the
source and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open scoped Classical ArithmeticFunction.omega

-- port: the instance `IsProbabilityMeasure (gaussianReal 0 1)` of `cdf` (a closed condition, dropped
-- by the dump; old left `stdNormalCDF.WellDefinedAt` unproved at `erdos_kac`).
@[well_defined by infer_instance]
noncomputable def stdNormalCDF (z : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z

@[well_defined if [(0 : ℝ) < (↑n : ℝ),
    (0 : ℝ) < Real.log (↑n : ℝ),
    n ≠ (0 : ℕ),
    (0 : ℝ) ≤ Real.log (Real.log (↑n : ℝ)),
    √(Real.log (Real.log (↑n : ℝ))) ≠ (0 : ℝ)]
  by all_goals try wd_conds]
noncomputable def normalizedOmega (n : ℕ) : ℝ :=
  let ll := Real.log (Real.log (n : ℝ))
  ((ω n : ℝ) - ll) / Real.sqrt ll

@[AMS 11]
theorem erdos_kac (a b : ℝ) (hab : a < b) :
    Filter.Tendsto
      (fun N : ℕ =>
        ((Finset.Icc 1 N |>.filter fun n =>
            a ≤ normalizedOmega n ∧ normalizedOmega n ≤ b).card : ℝ) / (N : ℝ))
      Filter.atTop
      (nhds (stdNormalCDF b - stdNormalCDF a)) := by sorry

-- not refactored: needs explicit default values (`normalizedOmega n` for `n ≤ 2`, the ratio at
-- `N = 0`); postponed.
-- junk, benign: `normalizedOmega n` divides by `√(log (log n))`, which is junk (`√` of a negative
-- number, or `0`) for `n ≤ 2` (`log (log n) > 0` from `n = 3`, as `log 3 > 1`), and `card / N` is
-- junk at `N = 0`. Finitely many terms do not change the limit; the intended statement only
-- concerns large `n` and `N`.
#well_defined_obligations erdos_kac
attribute [well_defined by all_goals try wd_eventually] erdos_kac

end Main
