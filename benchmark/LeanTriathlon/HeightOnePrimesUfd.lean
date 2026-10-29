/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/HeightOnePrimesUfd.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `HeightOnePrimesUfd`

Mirrored from `LiveLeanTriathlonSorry/HeightOnePrimesUfd/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Ideal

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]

@[AMS 13]
theorem Ideal.ufd_iff_height_one_primes_principal :
    UniqueFactorizationMonoid R ↔
    -- ported: `Ideal.primeHeight` is private now; `Ideal.height` equals it on primes.
    ∀ (p : Ideal R) [p.IsPrime], p.height = 1 → p.IsPrincipal := by sorry

#well_defined_obligations Ideal.ufd_iff_height_one_primes_principal
attribute [well_defined] Ideal.ufd_iff_height_one_primes_principal

end Main
