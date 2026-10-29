module

public import Mathlib.Order.Filter.Cofinite
import all Mathlib.Order.Filter.Cofinite
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Max
public import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
public import WellDefinedMathlib.Mathlib.Data.Finset.Prod
public import WellDefinedMathlib.Mathlib.Data.Fintype.Card
public import WellDefinedMathlib.Mathlib.Data.Nat.Bits
public import WellDefinedMathlib.Mathlib.Data.PNat.Notation
public import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Well-definedness tags for `Mathlib.Order.Filter.Cofinite`

Mirror of `Mathlib.Order.Filter.Cofinite` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Order.Filter.Cofinite`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Filter.cofinite.{u_2} {α : Type u_2} : Filter α
--|   The cofinite filter is the filter of subsets whose complements are finite.
-- total

/-! ## Tags of operations not declared in this module -/
