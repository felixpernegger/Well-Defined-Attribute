# Vendored: `FormalConjecturesForMathlib`

`FormalConjecturesForMathlib/` and `FormalConjecturesForMathlib.lean` are copied from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures), branch `v4.34`,
commit `12eb5ac3` (2026-09-19, the newest commit on Lean v4.34.0-rc2), Copyright 2025-2026 The
Formal Conjectures Authors, licensed under the Apache License, Version 2.0 (`LICENSE`).

Module names are unchanged. Changes made to compile against Mathlib v4.35.0-rc2 are marked with
`-- WellDefined: …` comments (`grep -rn "WellDefined:" vendor/` lists them). Removed modules, now in Mathlib:
`FormalConjecturesForMathlib.Data.Nat.MaxPrimeFac` (`Mathlib.Data.Nat.MaxPrimeFac`).
Well-definedness tags for these declarations live in the mirror
`old/WellDefinedMathlib/FormalConjecturesForMathlib/` (see `old/scripts/mirror.py`).

`FormalConjecturesUtil/` and `FormalConjecturesUtil.lean` (the `answer(…)` elaborator and the
`category`/`AMS` attributes that the problem files use) are copied from the same repository at
commit `12eb5ac3` (the `v4.34` bump), for the Erdős and Wikipedia benchmarks (`old/benchmark/ErdosProblems/`,
`old/benchmark/Wikipedia/`). They
build unchanged against Mathlib v4.35.0-rc2. Not vendored: `FormalConjecturesUtil/Linters/`
(development tooling); the root imports `FormalConjecturesUtil.Attributes.Basic` in their place
(`-- WellDefined:`).

# Vendored: `LiveLeanTriathlonSorry` (support layer only)

`LiveLeanTriathlonSorry/Mathlib/`, `LiveLeanTriathlonSorry/Util/` and a root
`LiveLeanTriathlonSorry.lean` (importing exactly these) are copied from
[LeanTriathlon](https://github.com/project-numina/LeanTriathlon), branch `main`, commit `2aede42`
(2026-06-27, Lean v4.30.0-rc2), Copyright 2025-2026 Project Numina and contributors, licensed under
the Apache License, Version 2.0 (`LICENSE`). They are the declarations missing from Mathlib that the
problem statements use; the problems themselves (`LiveLeanTriathlonSorry/<Name>/All.lean`) are not
vendored but mirrored into `old/benchmark/LeanTriathlon/` (see `old/benchmark/README.md`).

Module names are unchanged. Changes made to compile against Mathlib v4.35.0-rc2 are marked with
`-- WellDefined: …` comments; proofs broken by the Mathlib bump are replaced by `sorry` (marked
the same way), since only the statements matter here. Removed modules, used by no problem:
`Mathlib.{Algebra.Lie.Killing, Algebra.Lie.Solvable, Algebra.Module.Matrix.Basic,
Algebra.Module.Matrix.Defs, Analysis.Complex.Norm, Data.Fintype.Card,
MeasureTheory.Measure.MeasureSpaceDef, Order.Antichain, Order.Interval.Set.Defs,
Probability.Process.Adapted, Topology.Connected.LocallyConnected}` (under
`LiveLeanTriathlonSorry.`). Well-definedness tags for these declarations live in the mirror
`old/WellDefinedMathlib/LiveLeanTriathlonSorry/`.
