module

public import Mathlib.NumberTheory.LucasLehmer
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Well-definedness tags for `Mathlib.NumberTheory.LucasLehmer`

The tags that can first be stated in `Mathlib.NumberTheory.LucasLehmer` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def LucasLehmer.lucasLehmerResidue (p : ℕ) : ZMod (2 ^ p - 1)
--|   The Lucas-Lehmer residue is `s p (p-2)` in `ZMod (2^p - 1)`.
-- Questionable: `s (p - 2)` in `ZMod (2 ^ p - 1)`; for `p < 2` the
-- index is the truncated `p - 2 = 0` (`p = 1` gives the residue `0` in `ZMod 1`, so the test
-- "passes" for the non-prime `mersenne 1 = 1`). Condition of `residue_eq_zero_iff_sMod_eq_zero`.
declare_well_defined (p : ℕ) : LucasLehmer.lucasLehmerResidue p if 1 < p

--| def LucasLehmer.q (p : ℕ) : ℕ+
--|   `q` is defined as the minimum factor of `mersenne p`, bundled as an `ℕ+`.
-- `Nat.minFac (mersenne p)`, junk as `Nat.minFac 1 = 1` exactly when `p = 1`.
declare_well_defined (p : ℕ) : LucasLehmer.q p if p ≠ 1 by
  · rcases p with _ | _ | p
    · simp [mersenne]
    · exact absurd rfl h_wd
    · have := Nat.one_lt_two_pow (n := p + 2) (by omega)
      unfold mersenne
      omega

/-! ## Tags of operations not declared in this module -/
