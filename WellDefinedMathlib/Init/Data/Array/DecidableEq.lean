module

public import Init.Data.Array.DecidableEq
import all Init.Data.Array.DecidableEq
public import WellDefined
public import WellDefinedMathlib.Init.Data.List.Lemmas
public import WellDefinedMathlib.Init.Data.Nat.Lemmas

/-!
# Well-definedness tags for `Init.Data.Array.DecidableEq`

Mirror of `Init.Data.Array.DecidableEq` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Init.Data.Array.DecidableEq`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Array.instDecidableEqImpl.{u_1} {α : Type u_1} [DecidableEq α] : DecidableEq (Array α)
-- total

--| def Array.instDecidableEqEmpImpl.{u_1} {α : Type u_1} (xs : Array α) :
--|    Decidable (xs = #[])
-- total

--| def Array.instDecidableEmpEqImpl.{u_1} {α : Type u_1} (xs : Array α) :
--|    Decidable (#[] = xs)
-- total

/-! ## Tags of operations not declared in this module -/
