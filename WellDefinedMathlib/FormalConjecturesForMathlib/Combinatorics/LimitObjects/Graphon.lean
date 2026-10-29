module

public import FormalConjecturesForMathlib.Combinatorics.LimitObjects.Graphon
import all FormalConjecturesForMathlib.Combinatorics.LimitObjects.Graphon
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Finite
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.LimitObjects.Graphon`

Mirror of `FormalConjecturesForMathlib.Combinatorics.LimitObjects.Graphon` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.LimitObjects.Graphon`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev LimitObjects.UnitInterval : Type
--|   The unit interval `[0, 1]`.
-- total

--| instance LimitObjects.instCoeFunGraphonForallProdUnitInterval :
--|    CoeFun LimitObjects.Graphon fun x ↦
--|      LimitObjects.UnitInterval × LimitObjects.UnitInterval → LimitObjects.UnitInterval

--| def LimitObjects.Graphon.evalSym2 (W : LimitObjects.Graphon)
--|    (e : Sym2 LimitObjects.UnitInterval) : ℝ
--|   Evaluate a graphon on an unordered pair of vertices in `Sym2 UnitInterval` as a real number.
-- total

--| def LimitObjects.Graphon.evalEdge.{u_1} {V : Type u_1} (W : LimitObjects.Graphon)
--|    (x : V → LimitObjects.UnitInterval) (e : Sym2 V) : ℝ
--|   Given a configuration `x : V → UnitInterval` and an edge `e : Sym2 V`, evaluate `W` on the
--|   endpoints as a real number.
-- total

--| def LimitObjects.graphonHomIntegrand.{u_1} {V : Type u_1} [Fintype V] (H : SimpleGraph V)
--|    [DecidableRel H.Adj] (W : LimitObjects.Graphon)
--|    (x : V → LimitObjects.UnitInterval) : ℝ
--|   The integrand for the homomorphism density $t(H, W)$ of a simple graph $H$ in a graphon $W$
--|   given a configuration `x : V → [0, 1]`.
-- total

--| def LimitObjects.graphonHomDensity.{u_1} {V : Type u_1} [Fintype V] (H : SimpleGraph V)
--|    [DecidableRel H.Adj] (W : LimitObjects.Graphon) : ℝ
--|   The **homomorphism density** $t(H, W)$ of a finite simple graph $H$ in a graphon $W$ on $[0,
--|   1]$ equipped with the Lebesgue measure `volume`.
-- The integrand is measurable and bounded by `1` on a probability space, so the
-- Bochner integral is never the non-integrable junk `0`.
-- total

--| def LimitObjects.graphonEdgeDensity (W : LimitObjects.Graphon) : ℝ
--|   The **edge density** of a graphon $W$ on $[0, 1]^2 \to [0, 1]$ equipped with the Lebesgue
--|   measure `volume`.
-- `W` is measurable with values in `[0, 1]` on a probability space: integrable.
-- total

/-! ## Tags of operations not declared in this module -/
