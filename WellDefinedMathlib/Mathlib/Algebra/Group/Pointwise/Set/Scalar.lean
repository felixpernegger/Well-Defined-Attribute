module

public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import all Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Order.SymmDiff

/-!
# Well-definedness tags for `Mathlib.Algebra.Group.Pointwise.Set.Scalar`

Mirror of `Mathlib.Algebra.Group.Pointwise.Set.Scalar` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Algebra.Group.Pointwise.Set.Scalar`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Set.smulSet.{u_1, u_2} {α : Type u_1} {β : Type u_2} [SMul α β] : SMul α (Set β)
--|   The dilation of set `x • s` is defined as `{x • y | y ∈ s}` in scope `Pointwise`.
-- total

--| def Set.vaddSet.{u_1, u_2} {α : Type u_1} {β : Type u_2} [VAdd α β] : VAdd α (Set β)
--|   The translation of set `x +ᵥ s` is defined as `{x +ᵥ y | y ∈ s}` in scope `Pointwise`.
-- total

--| def Set.smul.{u_1, u_2} {α : Type u_1} {β : Type u_2} [SMul α β] : SMul (Set α) (Set β)
--|   The pointwise scalar multiplication of sets `s • t` is defined as `{x • y | x ∈ s, y ∈ t}` in
--|   scope `Pointwise`.
-- total

--| def Set.vadd.{u_1, u_2} {α : Type u_1} {β : Type u_2} [VAdd α β] : VAdd (Set α) (Set β)
--|   The pointwise scalar addition of sets `s +ᵥ t` is defined as `{x +ᵥ y | x ∈ s, y ∈ t}` in
--|   locale `Pointwise`.
-- total

--| instance Set.vsub.{u_1, u_2} {α : Type u_1} {β : Type u_2} [VSub α β] : VSub (Set α) (Set β)

--| instance Set.sdiv.{u_1, u_2} {α : Type u_1} {β : Type u_2} [SDiv α β] : SDiv (Set α) (Set β)

/-! ## Tags of operations not declared in this module -/
