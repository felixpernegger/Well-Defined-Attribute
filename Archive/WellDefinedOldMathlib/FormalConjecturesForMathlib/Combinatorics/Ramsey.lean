import FormalConjecturesForMathlib.Combinatorics.Ramsey
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Data.Finset.Max
import WellDefinedOldMathlib.Mathlib.Data.Finset.Powerset
import WellDefinedOldMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic
import WellDefinedOldMathlib.Mathlib.Order.Interval.Multiset

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.Ramsey`

Mirror of `FormalConjecturesForMathlib.Combinatorics.Ramsey` (see `Archive/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.Ramsey`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Combinatorics.hypergraphRamsey (r n : ℕ) : ℕ
--|   The `r`-uniform hypergraph Ramsey number `R_r(n)`. The smallest natural number `m` such that
--|   every 2-coloring of the `r`-subsets of a set of size `m` contains a monochromatic subset of
--|   size `n`.
-- The `sInf` is over a nonempty set for all `r n` (hypergraph Ramsey theorem; for `r > n` or
-- `r = 0` already `m = n` works), so the junk `sInf ∅ = 0` never occurs.
-- total

/-! ## Tags of operations not declared in this module -/
