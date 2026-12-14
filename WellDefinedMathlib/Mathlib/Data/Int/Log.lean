module

public import Mathlib.Data.Int.Log
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Order.Floor.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Log

/-!
# Well-definedness tags for `Mathlib.Data.Int.Log`

The tags that can first be stated in `Mathlib.Data.Int.Log` (see `scripts/mirror.py`). The imports
and the `--|` lines (the signature and the docstring of the declaration tagged below them) are
generated; everything else is written by hand.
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

/-! ## Tags of operations not declared in this module -/
