/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

/-! # LeanTriathlon: `RobinTheorem`

Mirrored from `LiveLeanTriathlonSorry/RobinTheorem/All.lean`, then maintained by hand (edits marked
`-- ported:`). See `benchmark/README.md` for the source and the markers, and
`benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open ArithmeticFunction.sigma Real

@[AMS 11]
theorem robin : RiemannHypothesis ↔ ∀ n > 5040,
    σ 1 n < exp (eulerMascheroniConstant) * n * log (log n) := by sorry

#well_defined_obligations robin
attribute [well_defined by
  all_goals first | wd_arith | wd_lt_tactics
  ] robin

end Main
