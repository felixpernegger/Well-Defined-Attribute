module

public import FormalConjecturesForMathlib.Combinatorics.LimitObjects.Tournamenton
import all FormalConjecturesForMathlib.Combinatorics.LimitObjects.Tournamenton
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.FormalConjecturesForMathlib.Combinatorics.LimitObjects.Graphon

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.LimitObjects.Tournamenton`

Mirror of `FormalConjecturesForMathlib.Combinatorics.LimitObjects.Tournamenton` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.LimitObjects.Tournamenton`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance LimitObjects.instCoeFunTournamentonForallProdUnitInterval :
--|    CoeFun LimitObjects.Tournamenton fun x ↦
--|      LimitObjects.UnitInterval × LimitObjects.UnitInterval → LimitObjects.UnitInterval

--| def LimitObjects.digraphEdgeFinset.{u_1} {V : Type u_1} [Fintype V] (D : Digraph V)
--|    [DecidableRel D.Adj] : Finset (V × V)
--|   The directed edge finset of a finite digraph.
-- total

--| def LimitObjects.tournamentonHomIntegrand.{u_1} {V : Type u_1} [Fintype V] (D : Digraph V)
--|    [DecidableRel D.Adj] (W : LimitObjects.Tournamenton)
--|    (x : V → LimitObjects.UnitInterval) : ℝ
--|   The integrand for the homomorphism density $t_{\vec{T}}(W)$ of a digraph $D$ in a tournamenton
--|   $W$ given a configuration `x : V → [0, 1]`.
-- total

--| def LimitObjects.tournamentonHomDensity.{u_1} {V : Type u_1} [Fintype V] (D : Digraph V)
--|    [DecidableRel D.Adj] (W : LimitObjects.Tournamenton) : ℝ
--|   The **homomorphism density** $t_{\vec{T}}(W)$ of a digraph $D$ in a tournamenton $W$ on $[0,
--|   1]$ equipped with the Lebesgue measure `volume`.
-- A Bochner integral, but the integrand is a measurable product of values in `[0, 1]` on a
-- probability space, so it is always integrable.
-- total

/-! ## Tags of operations not declared in this module -/
