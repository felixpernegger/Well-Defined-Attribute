module

public import Mathlib.NumberTheory.LucasLehmer
import all Mathlib.NumberTheory.LucasLehmer
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.NumberTheory.Fermat

/-!
# Well-definedness tags for `Mathlib.NumberTheory.LucasLehmer`

Mirror of `Mathlib.NumberTheory.LucasLehmer` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.NumberTheory.LucasLehmer`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def mersenne (p : ℕ) : ℕ
--|   The Mersenne numbers, 2^p - 1.
-- `2 ^ p ≥ 1`, so the truncated subtraction never truncates.
-- total

--| def LucasLehmer.s : ℕ → ℤ
--|   The recurrence `s (i+1) = (s i)^2 - 2` in `ℤ`.
-- total

--| def LucasLehmer.sZMod (p a✝ : ℕ) : ZMod (2 ^ p - 1)
--|   The recurrence `s (i+1) = (s i)^2 - 2` in `ZMod (2^p - 1)`.
-- total

--| def LucasLehmer.sMod (p : ℕ) : ℕ → ℤ
--|   The recurrence `s (i+1) = ((s i)^2 - 2) % (2^p - 1)` in `ℤ`.
-- total

--| def LucasLehmer.lucasLehmerResidue (p : ℕ) : ZMod (2 ^ p - 1)
--|   The Lucas-Lehmer residue is `s p (p-2)` in `ZMod (2^p - 1)`.
-- Questionable: `s (p - 2)` in `ZMod (2 ^ p - 1)`; for `p < 2` the
-- index is the truncated `p - 2 = 0` (`p = 1` gives the residue `0` in `ZMod 1`, so the test
-- "passes" for the non-prime `mersenne 1 = 1`). Condition of `residue_eq_zero_iff_sMod_eq_zero`.
declare_well_defined (p : ℕ) : LucasLehmer.lucasLehmerResidue p if 1 < p

--| def LucasLehmer.LucasLehmerTest (p : ℕ) : Prop
--|   **Lucas-Lehmer Test**: a Mersenne number `2^p-1` is prime if and only if the Lucas-Lehmer
--|   residue `s p (p-2) % (2^p - 1)` is zero.
-- total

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

--| def LucasLehmer.X (q : ℕ) : Type
--|   We construct the ring `X q` as ℤ/qℤ + √3 ℤ/qℤ.
-- total

--| instance LucasLehmer.X.instAddCommGroup {q : ℕ} : AddCommGroup (LucasLehmer.X q)

--| instance LucasLehmer.X.instMul {q : ℕ} : Mul (LucasLehmer.X q)

--| instance LucasLehmer.X.instOne {q : ℕ} : One (LucasLehmer.X q)

--| instance LucasLehmer.X.instMonoid {q : ℕ} : Monoid (LucasLehmer.X q)

--| instance LucasLehmer.X.instNatCast {q : ℕ} : NatCast (LucasLehmer.X q)

--| instance LucasLehmer.X.instAddGroupWithOne {q : ℕ} : AddGroupWithOne (LucasLehmer.X q)

--| instance LucasLehmer.X.instRing {q : ℕ} : Ring (LucasLehmer.X q)

--| instance LucasLehmer.X.instCommRing {q : ℕ} : CommRing (LucasLehmer.X q)

--| def LucasLehmer.X.ω {q : ℕ} : LucasLehmer.X q
--|   We define `ω = 2 + √3`.
-- total

--| def LucasLehmer.X.ωb {q : ℕ} : LucasLehmer.X q
--|   We define `ωb = 2 - √3`, which is the inverse of `ω`.
-- total

--| def LucasLehmer.X.α {q : ℕ} : LucasLehmer.X q
--|   We define `α = √3`.
-- total

--| instance LucasLehmer.X.instCoeZMod {q : ℕ} : Coe (ZMod q) (LucasLehmer.X q)

--| instance LucasLehmer.X.instFintype {q : ℕ} [NeZero q] : Fintype (LucasLehmer.X q)

--| def LucasLehmer.ωUnit (p : ℕ) : (LucasLehmer.X ↑(LucasLehmer.q p))ˣ
--|   `ω` as an element of the group of units.
-- total

--| def LucasLehmer.norm_num_ext.sModNat (q : ℕ) : ℕ → ℕ
--|   Version of `sMod` that is `ℕ`-valued. One should have `q = 2 ^ p - 1`. This can be reduced by
--|   the kernel.
-- skip: implementation detail of the `norm_num` extension for `LucasLehmerTest`

--| def LucasLehmer.norm_num_ext.sModNatTR (q k : ℕ) : ℕ
--|   Tail-recursive version of `sModNat`.
-- skip: implementation detail of the `norm_num` extension for `LucasLehmerTest`

--| def LucasLehmer.norm_num_ext.sModNatTR.go (q : ℕ) : ℕ → ℕ → ℕ
--|   Helper function for `sMod''`.
-- skip: implementation detail of the `norm_num` extension for `LucasLehmerTest`

--| def LucasLehmer.norm_num_ext.sModNatAux (b q : ℕ) : ℕ → ℕ
--|   Generalization of `sModNat` with arbitrary base case, useful for proving `sModNatTR` and
--|   `sModNat` agree.
-- skip: implementation detail of the `norm_num` extension for `LucasLehmerTest`

--| def LucasLehmer.norm_num_ext.sModNat_aux (b q : ℕ) : ℕ → ℕ
--|   **Alias** of `LucasLehmer.norm_num_ext.sModNatAux`.
--|
--|   ---
--|
--|   Generalization of `sModNat` with arbitrary base case, useful for proving `sModNatTR` and
--|   `sModNat` agree.
-- skip: implementation detail of the `norm_num` extension for `LucasLehmerTest`

--| def LucasLehmer.norm_num_ext.evalLucasLehmerTest : Mathlib.Meta.NormNum.NormNumExt
--|   Calculate `LucasLehmer.LucasLehmerTest p` for `2 ≤ p` by using kernel reduction for the
--|   `sMod'` function.
-- skip: `norm_num` extension (meta code)

/-! ## Tags of operations not declared in this module -/
