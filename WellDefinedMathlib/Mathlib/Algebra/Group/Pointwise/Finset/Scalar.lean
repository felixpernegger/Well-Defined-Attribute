module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import all Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import WellDefinedMathlib.Mathlib.Data.Finset.Lattice.Fold
public import WellDefinedMathlib.Mathlib.Data.Finset.Prod
public import WellDefinedMathlib.Mathlib.Data.Fintype.Card

/-!
# Well-definedness tags for `Mathlib.Algebra.Group.Pointwise.Finset.Scalar`

Mirror of `Mathlib.Algebra.Group.Pointwise.Finset.Scalar` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Algebra.Group.Pointwise.Finset.Scalar`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.smul.{u_1, u_2} {α : Type u_1} {β : Type u_2} [DecidableEq β] [SMul α β] :
--|    SMul (Finset α) (Finset β)
--|   The pointwise product of two finsets `s` and `t`: `s • t = {x • y | x ∈ s, y ∈ t}`.
-- total

--| def Finset.vadd.{u_1, u_2} {α : Type u_1} {β : Type u_2} [DecidableEq β] [VAdd α β] :
--|    VAdd (Finset α) (Finset β)
--|   The pointwise sum of two finsets `s` and `t`: `s +ᵥ t = {x +ᵥ y | x ∈ s, y ∈ t}`.
-- total

--| def Finset.smulFinset.{u_1, u_2} {α : Type u_1} {β : Type u_2} [DecidableEq β]
--|    [SMul α β] : SMul α (Finset β)
--|   The scaling of a finset `s` by a scalar `a`: `a • s = {a • x | x ∈ s}`.
-- total

--| def Finset.vaddFinset.{u_1, u_2} {α : Type u_1} {β : Type u_2} [DecidableEq β]
--|    [VAdd α β] : VAdd α (Finset β)
--|   The translation of a finset `s` by a vector `a`: `a +ᵥ s = {a +ᵥ x | x ∈ s}`.
-- total

--| def Finset.sdiv.{u_1, u_2} {α : Type u_1} {β : Type u_2} [SDiv α β] [DecidableEq α] :
--|    SDiv (Finset α) (Finset β)
--|   The pointwise division of two finsets `s` and `t`: `s /ₛ t = {x /ₛ y | x ∈ s, y ∈ t}`.
-- total

--| def Finset.vsub.{u_1, u_2} {α : Type u_1} {β : Type u_2} [VSub α β] [DecidableEq α] :
--|    VSub (Finset α) (Finset β)
--|   The pointwise subtraction of two finsets `s` and `t`: `s -ᵥ t = {x -ᵥ y | x ∈ s, y ∈ t}`.
-- total

/-! ## Tags of operations not declared in this module -/
