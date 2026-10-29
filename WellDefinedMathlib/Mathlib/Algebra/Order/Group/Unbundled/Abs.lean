module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
import all Mathlib.Algebra.Order.Group.Unbundled.Abs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Equiv.Defs
public import WellDefinedMathlib.Mathlib.Data.Set.Operations
public import WellDefinedMathlib.Mathlib.Logic.Embedding.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.Order.Group.Unbundled.Abs`

Mirror of `Mathlib.Algebra.Order.Group.Unbundled.Abs` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Algebra.Order.Group.Unbundled.Abs`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def mabs.{u_1} {α : Type u_1} [Lattice α] [Group α] (a : α) : α
--|   `mabs a`, denoted `|a|ₘ`, is the absolute value of `a`.
-- total

--| def abs.{u_1} {α : Type u_1} [Lattice α] [AddGroup α] (a : α) : α
--|   `abs a`, denoted `|a|`, is the absolute value of `a`
-- total

--| def LatticeOrderedAddCommGroup.IsSolid.{u_1} {α : Type u_1} [Lattice α] [AddCommGroup α]
--|    (s : Set α) : Prop
--|   A set `s` in a lattice ordered group is *solid* if for all `x ∈ s` and all `y ∈ α` such that
--|   `|y| ≤ |x|`, then `y ∈ s`.
-- total

--| def LatticeOrderedAddCommGroup.solidClosure.{u_1} {α : Type u_1} [Lattice α]
--|    [AddCommGroup α] (s : Set α) : Set α
--|   The solid closure of a subset `s` is the smallest superset of `s` that is solid.
-- total

/-! ## Tags of operations not declared in this module -/
