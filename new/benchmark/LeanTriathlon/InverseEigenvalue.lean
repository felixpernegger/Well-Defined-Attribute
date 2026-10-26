/-
Copyright (c) 2025 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.NormNum.GCD
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/InverseEigenvalue.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `InverseEigenvalue`

Mirrored from `LiveLeanTriathlonSorry/InverseEigenvalue/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main
assert_not_exists Module.End.inv_eigenvalue_iff Matrix.GeneralLinearGroup.inv_eigenvalue

@[AMS 15]
theorem Module.End.inv_eigenvalue_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r : Rˣ) (f : M ≃ₗ[R] M) : Module.End.HasEigenvalue f.toLinearMap r ↔
    Module.End.HasEigenvalue f⁻¹.toLinearMap r⁻¹.1 := by sorry

#well_defined_obligations Module.End.inv_eigenvalue_iff
attribute [well_defined] Module.End.inv_eigenvalue_iff

end Main
