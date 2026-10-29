import Mathlib.Data.Nat.Factors
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Group.Equiv.Defs
import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedMathlib.Mathlib.Data.List.Defs
import WellDefinedMathlib.Mathlib.Data.Nat.Find
import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
import WellDefinedMathlib.Mathlib.Data.Set.Operations
import WellDefinedMathlib.Mathlib.Logic.Embedding.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Factors`

Mirror of `Mathlib.Data.Nat.Factors` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Nat.Factors`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.primeFactorsList : ℕ → List ℕ
--|   `primeFactorsList n` is the prime factorization of `n`, listed in increasing order.
-- `Nat.primeFactorsList 0 = []` is not documented.
declare_well_defined (n : ℕ) : n.primeFactorsList if n ≠ 0 by
  · exact Nat.minFac_dvd _
  · exact (Nat.minFac_pos _).ne'
  · exact (Nat.div_pos (Nat.minFac_le (by omega)) (Nat.minFac_pos _)).ne'

/-! ## Tags of operations not declared in this module -/
