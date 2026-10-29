module

public import Init.Data.Option.BasicAux
import all Init.Data.Option.BasicAux
public import WellDefined
public import WellDefinedMathlib.Init.Util

/-!
# Well-definedness tags for `Init.Data.Option.BasicAux`

Mirror of `Init.Data.Option.BasicAux` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.Option.BasicAux`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Option.get!.{u} {α : Type u} [Inhabited α] : Option α → α
--|   Extracts the value from an `Option`, panicking on `none`.
-- Panics (value `default`) on `none`.
declare_well_defined {α : Type _} [Inhabited α] (o : Option α) : o.get! if o ≠ none

/-! ## Tags of operations not declared in this module -/
