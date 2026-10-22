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
