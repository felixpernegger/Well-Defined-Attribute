module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Circumference
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Circumference`

The tags that can first be stated in
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Circumference` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.circumference.{u_1} {α : Type u_1} (G : SimpleGraph α)
--|    [DecidableRel G.Adj] : ℕ
--|   `circumference G` is the length of the longest cycle in `G`. It is `0` when `G` is acyclic.
-- Questionable: `0` for acyclic graphs is documented (Diestel's convention, and
-- `sSup ∅ = ⊥`), but there is no longest cycle. `Fintype α` is not an argument, so unbounded
-- cycle lengths of infinite graphs also give the `sSup` junk `0`.
declare_well_defined {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj] :
  G.circumference if [G.cycleLengths.Nonempty, BddAbove G.cycleLengths]

/-! ## Tags of operations not declared in this module -/
