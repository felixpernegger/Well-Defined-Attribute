module

public import Init.GetElem
public import WellDefined
public import WellDefinedMathlib.Init.Util

/-!
# Well-definedness tags for `Init.GetElem`

The tags that can first be stated in `Init.GetElem` (see `scripts/mirror.py`). The imports and the
`--|` lines (the signature and the docstring of the declaration tagged below them) are generated;
everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def outOfBounds.{u_1} {α : Sort u_1} [Inhabited α] : α
-- Always junk: panics with the value `default`.
declare_well_defined {α : Sort _} [Inhabited α] : (outOfBounds : α) if False

--| def List.get!Internal.{u_1} {α : Type u_1} [Inhabited α] (as : List α) (i : Nat) : α
--|   Internal implementation of `as[i]!`. Do not use directly.
-- What `as[i]!` unfolds to; panics (value `default`) out of bounds.
declare_well_defined {α : Type _} [Inhabited α] (as : List α) (i : Nat) :
    as.get!Internal i if i < as.length by
  -- The fallthrough arm: the other arms did not match.
  cases as <;> cases i <;> subst_vars <;> simp_all

/-! ## Tags of operations not declared in this module -/

-- `xs[i]!` for every collection: panics with the value `default` unless the index is valid.
-- trusted: no value (an operation of a class)
declare_well_defined trusted {coll : Type _} {idx : Type _} {elem : Type _}
    {valid : coll → idx → Prop} [GetElem? coll idx elem valid] [Inhabited elem] (xs : coll)
    (i : idx) : xs[i]! if valid xs i
