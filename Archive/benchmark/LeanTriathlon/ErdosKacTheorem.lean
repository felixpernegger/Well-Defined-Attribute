/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedOldBenchmark

/-! # LeanTriathlon: `ErdosKacTheorem`

Mirrored from `LiveLeanTriathlonSorry/ErdosKacTheorem/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open scoped Classical ArithmeticFunction.omega

@[well_defined for body]
noncomputable def stdNormalCDF (z : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z

@[well_defined for body]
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
prove_well_defined erdos_kac

end Main
