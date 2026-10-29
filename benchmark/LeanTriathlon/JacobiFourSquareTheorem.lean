/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/JacobiFourSquareTheorem.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `JacobiFourSquareTheorem`

Mirrored from `LiveLeanTriathlonSorry/JacobiFourSquareTheorem/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Nat

@[AMS 11]
theorem jacobi (n : ℕ) (hn : 0 < n) : {a : Fin 4 → ℤ | (↑n : ℤ) = ∑ i : Fin 4, (a i)^2}.ncard
    = 8 * ∑' m : {m : ℕ | m ∣ n ∧ ¬ 4 ∣ m}, m.val := by sorry

#well_defined_obligations jacobi
attribute [well_defined by
  · -- Each `|a i| ≤ a i ^ 2 ≤ n`: the representations lie in a box.
    refine (Set.Finite.pi (t := fun _ : Fin 4 => Set.Icc (-(n : ℤ)) n)
      fun _ => Set.finite_Icc _ _).subset ?_
    intro a ha i _
    have h1 : a i ^ 2 ≤ ∑ j, a j ^ 2 :=
      Finset.single_le_sum (f := fun j => a j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : |a i| ≤ a i ^ 2 := by
      have := Int.natAbs_le_self_sq (a i); rwa [Int.natCast_natAbs] at this
    have ha : (n : ℤ) = ∑ j, a j ^ 2 := ha
    exact abs_le.mp (h2.trans (h1.trans ha.symm.le))
  · -- A sum over divisors of `n > 0`.
    have : Finite {m : ℕ | m ∣ n ∧ ¬ 4 ∣ m} :=
      ((Nat.divisors n).finite_toSet.subset
        fun m hm => Nat.mem_divisors.mpr ⟨hm.1, hn.ne'⟩).to_subtype
    exact Summable.of_finite
  ] jacobi

end Main
