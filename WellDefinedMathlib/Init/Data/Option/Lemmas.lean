module

public import Init.Data.Option.Lemmas
import all Init.Data.Option.Lemmas
public import WellDefined
public import WellDefinedMathlib.Init.Data.Bool
public import WellDefinedMathlib.Init.Data.Option.BasicAux
public import WellDefinedMathlib.Init.Data.Option.Instances

/-!
# Well-definedness tags for `Init.Data.Option.Lemmas`

Mirror of `Init.Data.Option.Lemmas` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.Option.Lemmas`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Option.choice.{u_1} (α : Type u_1) : Option α
--|   An optional arbitrary element of a given type.
--|
--|   If `α` is non-empty, then there exists some `v : α` and this arbitrary element is `some v`.
--|   Otherwise, it is `none`.
-- An unspecified element, but every element is a legitimate value.
-- total

/-! ## Tags of operations not declared in this module -/
