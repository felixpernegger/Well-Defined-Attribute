module

public import FormalConjecturesForMathlib.Combinatorics.Additive.DifferenceBasis
import all FormalConjecturesForMathlib.Combinatorics.Additive.DifferenceBasis
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.Additive.DifferenceBasis`

Mirror of `FormalConjecturesForMathlib.Combinatorics.Additive.DifferenceBasis` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.Additive.DifferenceBasis`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.IsRatioBasis.{u_1} {G : Type u_1} [DecidableEq G] [Div G] (A S : Finset G) :
--|    Prop
--|   A finset $A$ is a *ratio basis* for $S$ if every element of $S$ is a ratio $a / b$ of two
--|   elements $a, b \in A$, i.e. $S \subseteq A / A$.
-- total

--| def Finset.IsDifferenceBasis.{u_1} {G : Type u_1} [DecidableEq G] [Sub G]
--|    (A S : Finset G) : Prop
--|   A finset $A$ is a *difference basis* for $S$ if every element of $S$ is a difference $a - b$
--|   of two elements $a, b \in A$, i.e. $S \subseteq A - A$.
-- total

/-! ## Tags of operations not declared in this module -/
