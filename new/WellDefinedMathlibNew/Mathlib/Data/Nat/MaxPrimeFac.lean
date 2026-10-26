import Mathlib.Data.Nat.MaxPrimeFac
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Data.Finset.Max
import WellDefinedMathlibNew.Mathlib.Data.Nat.PrimeFin
import WellDefinedMathlibNew.Mathlib.Order.ConditionallyCompleteLattice.Basic
import WellDefinedMathlibNew.Mathlib.Order.Interval.Multiset

/-!
# Well-definedness tags for `Mathlib.Data.Nat.MaxPrimeFac`

Mirror of `Mathlib.Data.Nat.MaxPrimeFac` (see `old/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Nat.MaxPrimeFac`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.maxPrimeFac (n : ℕ) : ℕ
--|   The greatest prime divisor of a natural number `n > 1`.
--|
--|   At the exceptional inputs `n = 0` and `n = 1`, it returns the explicit default `n` because
--|   `n.primeFactorsList` is empty.
declare_well_defined (n : ℕ) : Nat.maxPrimeFac n if 1 < n

/-! ## Tags of operations not declared in this module -/
