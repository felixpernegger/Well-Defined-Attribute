import FormalConjecturesForMathlib.NumberTheory.Harmonic
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Field.Defs
import WellDefinedMathlibNew.Mathlib.Data.Finset.Max
import WellDefinedMathlibNew.Mathlib.Data.Finset.Powerset
import WellDefinedMathlibNew.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedMathlibNew.Mathlib.Data.NNRat.Defs
import WellDefinedMathlibNew.Mathlib.Data.Nat.Bits
import WellDefinedMathlibNew.Mathlib.Data.PNat.Basic
import WellDefinedMathlibNew.Mathlib.NumberTheory.Harmonic.Defs
import WellDefinedMathlibNew.Mathlib.Order.Interval.Multiset
import WellDefinedMathlibNew.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.Harmonic`

Mirror of `FormalConjecturesForMathlib.NumberTheory.Harmonic` (see `new/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.Harmonic`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def harmonicBlock (n m : ℕ) : ℚ
--|   The block harmonic sum $\sum_{n\leq k\leq m}\frac{1}{k}$. For `n = 1` this is Mathlib's
--|   `harmonic`, see `harmonicBlock_one`.
-- `(0 : ℚ)⁻¹ = 0` for the term `k = 0`, which lies in `Icc 0 m` for every `m`. (The empty
-- block `m < n` is honestly `0`.)
declare_well_defined trusted (n m : ℕ) : harmonicBlock n m if n ≠ 0

/-! ## Tags of operations not declared in this module -/
