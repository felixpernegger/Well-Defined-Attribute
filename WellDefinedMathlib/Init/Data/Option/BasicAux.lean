module

public import Init.Data.Option.BasicAux
public import WellDefined
public import WellDefinedMathlib.Init.Util

/-!
# Well-definedness tags for `Init.Data.Option.BasicAux`

The tags that can first be stated in `Init.Data.Option.BasicAux` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Option.get!.{u} {α : Type u} [Inhabited α] : Option α → α
--|   Extracts the value from an `Option`, panicking on `none`.
-- Panics (value `default`) on `none`.
declare_well_defined {α : Type _} [Inhabited α] (o : Option α) : o.get! if o ≠ none

/-! ## Tags of operations not declared in this module -/
