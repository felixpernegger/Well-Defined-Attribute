import Mathlib.Data.Nat.Factors
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Equiv.Defs
import WellDefinedOldMathlib.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedOldMathlib.Mathlib.Data.List.Defs
import WellDefinedOldMathlib.Mathlib.Data.Nat.Find
import WellDefinedOldMathlib.Mathlib.Data.Nat.Prime.Defs
import WellDefinedOldMathlib.Mathlib.Logic.Embedding.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Factors`

Mirror of `Mathlib.Data.Nat.Factors` (see `Archive/scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Nat.Factors`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.primeFactorsList : ℕ → List ℕ
--|   `primeFactorsList n` is the prime factorization of `n`, listed in increasing order.
-- `Nat.primeFactorsList 0 = []` is not documented.
declare_well_defined (n : ℕ) : n.primeFactorsList if n ≠ 0

/-! ## Tags of operations not declared in this module -/
