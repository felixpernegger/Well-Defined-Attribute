/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Ideal.Quotient.Basic
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/LeanTriathlon/FinitelyManyPrimesDimOne.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `FinitelyManyPrimesDimOne`

Mirrored from `LiveLeanTriathlonSorry/FinitelyManyPrimesDimOne/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Background

open Ideal

variable {R : Type*} [CommRing R]

instance PrimeSpectrum.finite_quotient [Finite (PrimeSpectrum R)] (I : Ideal R) :
    Finite (PrimeSpectrum (R ⧸ I)) :=
  Finite.of_injective (PrimeSpectrum.comap (Ideal.Quotient.mk I))
    (PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective)

end Background

section Main

open Ideal

variable {R : Type*} [CommRing R]

@[stacks 0ALV, AMS 13]

theorem Ring.krullDimLE_one_of_finite_primeSpectrum
    [IsNoetherianRing R] [Finite (PrimeSpectrum R)] :
    Ring.KrullDimLE 1 R := by sorry

#well_defined_obligations Ring.krullDimLE_one_of_finite_primeSpectrum
attribute [well_defined] Ring.krullDimLE_one_of_finite_primeSpectrum

end Main
