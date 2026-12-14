module

public import Mathlib.Data.Finset.Image
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Filter

/-!
# Well-definedness tags for `Mathlib.Data.Finset.Image`

The tags that can first be stated in `Mathlib.Data.Finset.Image` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Finset.image.{u_1, u_2} {α : Type u_1} {β : Type u_2} [DecidableEq β] (f : α → β)
--|    (s : Finset α) : Finset β
--|   `image f s` is the forward image of `s` under `f`.
-- The image only evaluates the function on the elements of the finset.
-- trusted: delegation, the body needs `DefinedAt (f x)` for all `x`, the tag gives it for `x ∈ s`
declare_well_defined trusted {α β : Type*} [DecidableEq β] (f : α → β) (s : Finset α) :
  s.image f if ∀ x ∈ s, DefinedAt (f x)

/-! ## Tags of operations not declared in this module -/
