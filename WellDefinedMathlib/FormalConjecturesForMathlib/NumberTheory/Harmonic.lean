module

public import FormalConjecturesForMathlib.NumberTheory.Harmonic
import all FormalConjecturesForMathlib.NumberTheory.Harmonic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Data.Finset.Max
public import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Bits
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic
public import WellDefinedMathlib.Mathlib.NumberTheory.Harmonic.Defs
public import WellDefinedMathlib.Mathlib.Order.Interval.Multiset
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.Harmonic`

Mirror of `FormalConjecturesForMathlib.NumberTheory.Harmonic` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.Harmonic`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def harmonicBlock (n m : ℕ) : ℚ
--|   The block harmonic sum $\sum_{n\leq k\leq m}\frac{1}{k}$. For `n = 1` this is Mathlib's
--|   `harmonic`, see `harmonicBlock_one`.
-- `(0 : ℚ)⁻¹ = 0` for the term `k = 0`, which lies in `Icc 0 m` for every `m`. (The empty
-- block `m < n` is honestly `0`.)
declare_well_defined (n m : ℕ) : harmonicBlock n m if n ≠ 0 by
  · intro x hx
    have := (Finset.mem_Icc.1 hx).1
    exact Nat.cast_ne_zero.2 (by omega)

/-! ## Tags of operations not declared in this module -/
