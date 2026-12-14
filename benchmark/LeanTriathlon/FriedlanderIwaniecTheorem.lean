/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

/-! # LeanTriathlon: `FriedlanderIwaniecTheorem`

Mirrored from `LiveLeanTriathlonSorry/FriedlanderIwaniecTheorem/All.lean`, then maintained by hand
(edits marked `-- ported:`). See `benchmark/README.md` for the source and the markers, and
`benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Nat

@[AMS 11]
theorem friedlander_iwaniec : {p : ℕ | p.Prime ∧ ∃ a b, p = a ^ 2 + b ^ 4}.Infinite := by sorry

#well_defined_obligations friedlander_iwaniec
attribute [well_defined] friedlander_iwaniec

end Main
