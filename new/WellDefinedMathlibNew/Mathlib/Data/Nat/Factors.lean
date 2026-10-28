import Mathlib.Data.Nat.Factors
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Equiv.Defs
import WellDefinedMathlibNew.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedMathlibNew.Mathlib.Data.List.Defs
import WellDefinedMathlibNew.Mathlib.Data.Nat.Find
import WellDefinedMathlibNew.Mathlib.Data.Nat.Prime.Defs
import WellDefinedMathlibNew.Mathlib.Logic.Embedding.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Factors`

Mirror of `Mathlib.Data.Nat.Factors` (see `new/scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Nat.Factors`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.primeFactorsList : ℕ → List ℕ
--|   `primeFactorsList n` is the prime factorization of `n`, listed in increasing order.
-- `Nat.primeFactorsList 0 = []` is not documented.
declare_well_defined trusted (n : ℕ) : n.primeFactorsList if n ≠ 0

/-! ## Tags of operations not declared in this module -/
