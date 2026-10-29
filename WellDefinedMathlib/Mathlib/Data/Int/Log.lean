module

public import Mathlib.Data.Int.Log
import all Mathlib.Data.Int.Log
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Order.Floor.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Log

/-!
# Well-definedness tags for `Mathlib.Data.Int.Log`

Mirror of `Mathlib.Data.Int.Log` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Mathlib.Data.Int.Log`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Int.log.{u_1} {R : Type u_1} [Semifield R] [LinearOrder R] [FloorSemiring R] (b : ℕ)
--|    (r : R) : ℤ
--|   The greatest power of `b` such that `b ^ log b r ≤ r`.
-- The greatest `k` with `b ^ k ≤ r`: there is none for `r ≤ 0` and no greatest for `b ≤ 1`;
-- the value is `0` there (`log_of_right_le_zero`, `log_of_left_le_one`), as for `Nat.log`.
declare_well_defined {R : Type*} [Semifield R] [LinearOrder R] [IsStrictOrderedRing R]
    [FloorSemiring R] (b : ℕ) (r : R) :
  Int.log b r if [1 < b, 0 < r] by
  · exact (Nat.floor_pos.2 h).ne'

--| def Int.zpowLogGi.{u_1} (R : Type u_1) [Semifield R] [LinearOrder R]
--|    [IsStrictOrderedRing R] [FloorSemiring R] {b : ℕ} (hb : 1 < b) :
--|    GaloisCoinsertion (fun z ↦ ⟨↑b ^ z, ⋯⟩) fun r ↦ Int.log b ↑r
--|   Over suitable subtypes, `zpow` and `Int.log` form a Galois coinsertion
-- On `Set.Ioi 0` with the hypothesis `1 < b`, where `Int.log` is honest.
-- total

--| def Int.clog.{u_1} {R : Type u_1} [Semifield R] [LinearOrder R] [FloorSemiring R] (b : ℕ)
--|    (r : R) : ℤ
--|   The least power of `b` such that `r ≤ b ^ log b r`.
-- The least `k` with `r ≤ b ^ k`: there is none for `r ≤ 0` and no least for `b ≤ 1`;
-- the value is `0` there (`clog_of_right_le_zero`, `clog_of_left_le_one`), as for `Nat.clog`.
declare_well_defined {R : Type*} [Semifield R] [LinearOrder R] [IsStrictOrderedRing R]
    [FloorSemiring R] (b : ℕ) (r : R) :
  Int.clog b r if [1 < b, 0 < r] by
  · exact inv_nonneg.2 h_wd_2.le
  · exact (Nat.floor_pos.2 ((one_le_inv₀ h_wd_2).2 (not_le.1 h).le)).ne'

--| def Int.clogZPowGi.{u_1} (R : Type u_1) [Semifield R] [LinearOrder R]
--|    [IsStrictOrderedRing R] [FloorSemiring R] {b : ℕ} (hb : 1 < b) :
--|    GaloisInsertion (fun r ↦ Int.clog b ↑r) fun z ↦ ⟨↑b ^ z, ⋯⟩
--|   Over suitable subtypes, `Int.clog` and `zpow` form a Galois insertion
-- On `Set.Ioi 0` with the hypothesis `1 < b`, where `Int.clog` is honest.
-- total

/-! ## Tags of operations not declared in this module -/
