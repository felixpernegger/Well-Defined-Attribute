import Mathlib.Data.Nat.PrimeFin
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Data.Finset.Powerset
import WellDefinedOldMathlib.Mathlib.Data.Fintype.Card
import WellDefinedOldMathlib.Mathlib.Data.Nat.Factors

/-!
# Well-definedness tags for `Mathlib.Data.Nat.PrimeFin`

Mirror of `Mathlib.Data.Nat.PrimeFin` (see `Archive/scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Nat.PrimeFin`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.primeFactors (n : ℕ) : Finset ℕ
--|   The prime factors of a natural number as a finset.
-- `0` has no factorization (as for `primeFactorsList` and `factorization`).
declare_well_defined (n : ℕ) : n.primeFactors if n ≠ 0

/-! ## Tags of operations not declared in this module -/
