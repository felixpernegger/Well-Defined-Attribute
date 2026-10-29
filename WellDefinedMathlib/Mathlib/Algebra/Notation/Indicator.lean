module

public import Mathlib.Algebra.Notation.Indicator
import all Mathlib.Algebra.Notation.Indicator
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Order.SymmDiff

/-!
# Well-definedness tags for `Mathlib.Algebra.Notation.Indicator`

Mirror of `Mathlib.Algebra.Notation.Indicator` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Algebra.Notation.Indicator`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Set.mulIndicator.{u_1, u_3} {α : Type u_1} {M : Type u_3} [One M] (s : Set α)
--|    (f : α → M) (x : α) : M
--|   `Set.mulIndicator s f a` is `f a` if `a ∈ s`, `1` otherwise.
-- `f a` on `s`, `1` off `s`: this is the definition, not junk.
-- total

--| def Set.indicator.{u_1, u_3} {α : Type u_1} {M : Type u_3} [Zero M] (s : Set α)
--|    (f : α → M) (x : α) : M
--|   `Set.indicator s f a` is `f a` if `a ∈ s`, `0` otherwise.
-- `f a` on `s`, `0` off `s`: this is the definition, not junk.
-- total

/-! ## Tags of operations not declared in this module -/
