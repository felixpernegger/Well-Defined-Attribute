module

public import Init.Util
public import WellDefined
public import WellDefinedMathlib.Init.Data.Fin.Basic
public import WellDefinedMathlib.Init.Data.Int.Basic
public import WellDefinedMathlib.Init.Data.List.Basic

/-!
# Well-definedness tags for `Init.Util`

The tags that can first be stated in `Init.Util` (see `scripts/mirror.py`). The imports and the
`--|` lines (the signature and the docstring of the declaration tagged below them) are generated;
everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def panicWithPos.{u} {α : Sort u} [Inhabited α] (modName : String) (line col : Nat)
--|    (msg : String) : α
-- What `panic! msg` expands to. Always junk: the value is `default`.
declare_well_defined {α : Sort _} [Inhabited α] (modName : String) (line col : Nat)
    (msg : String) : (panicWithPos modName line col msg : α) if False

--| def panicWithPosWithDecl.{u} {α : Sort u} [Inhabited α] (modName declName : String)
--|    (line col : Nat) (msg : String) : α
-- What `panic! msg` expands to inside a declaration. Always junk.
declare_well_defined {α : Sort _} [Inhabited α] (modName declName : String)
    (line col : Nat) (msg : String) :
    (panicWithPosWithDecl modName declName line col msg : α) if False

/-! ## Tags of operations not declared in this module -/
