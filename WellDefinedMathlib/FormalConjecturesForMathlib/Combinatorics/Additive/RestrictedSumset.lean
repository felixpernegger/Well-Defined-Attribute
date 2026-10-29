module

public import FormalConjecturesForMathlib.Combinatorics.Additive.RestrictedSumset
import all FormalConjecturesForMathlib.Combinatorics.Additive.RestrictedSumset
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Prod

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.Additive.RestrictedSumset`

Mirror of `FormalConjecturesForMathlib.Combinatorics.Additive.RestrictedSumset` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.Additive.RestrictedSumset`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.restrictedSumset.{u_1} {α : Type u_1} [Add α] [DecidableEq α] (S : Finset α) :
--|    Finset α
--|   The restricted sumset of a set $S$, denoted $S \hat{+} S$, is the set $\lbrace s_1 + s_2 :
--|   s_1, s_2 \in S, s_1 \neq s_2 \rbrace$.
-- total

/-! ## Tags of operations not declared in this module -/
