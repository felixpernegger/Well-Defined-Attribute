module

public import FormalConjecturesForMathlib.Combinatorics.Ramsey
import all FormalConjecturesForMathlib.Combinatorics.Ramsey
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Max
public import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic
public import WellDefinedMathlib.Mathlib.Order.Interval.Multiset

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.Ramsey`

Mirror of `FormalConjecturesForMathlib.Combinatorics.Ramsey` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.Ramsey`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Combinatorics.hypergraphRamsey (r n : ℕ) : ℕ
--|   The `r`-uniform hypergraph Ramsey number `R_r(n)`. The smallest natural number `m` such that
--|   every 2-coloring of the `r`-subsets of a set of size `m` contains a monochromatic subset of
--|   size `n`.
-- The `sInf` is over a nonempty set for all `r n` (hypergraph Ramsey theorem; for `r > n` or
-- `r = 0` already `m = n` works), so the junk `sInf ∅ = 0` never occurs.
-- total

/-! ## Tags of operations not declared in this module -/
