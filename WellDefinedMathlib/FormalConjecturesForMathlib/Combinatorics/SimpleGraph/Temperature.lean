module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Temperature
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Temperature
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Finite
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Temperature`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Temperature` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Temperature`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.temp_v.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α)
--|    [DecidableRel G.Adj] (v : α) : ℝ
--|   `temp_v G v = deg(v)/(n(G) - deg(v))`.
-- The `if n = deg then 0` branch is never taken (`deg v < n` in a loopless graph), so the
-- denominator is positive.
-- total

--| def SimpleGraph.MaxTemp.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α)
--|    [DecidableRel G.Adj] [Nonempty α] : ℝ
--|   Maximum of `temp_v` over all vertices.
-- `max'` of a nonempty finset (`[Nonempty α]`).
-- total

/-! ## Tags of operations not declared in this module -/
