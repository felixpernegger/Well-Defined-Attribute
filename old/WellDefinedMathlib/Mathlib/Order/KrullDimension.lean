import Mathlib.Order.KrullDimension
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedMathlib.Mathlib.Data.ENat.Basic
import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.Order.KrullDimension`

Mirror of `Mathlib.Order.KrullDimension` (see `old/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Order.KrullDimension`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Order.krullDim.{u_1} (α : Type u_1) [Preorder α] : WithBot ℕ∞
--|   The **Krull dimension** of a preorder `α` is the supremum of the rightmost index of all
--|   relation series of `α` ordered by `<`. If there is no series `a₀ < a₁ < ... < aₙ` in `α`, then
--|   its Krull dimension is defined to be negative infinity; if the length of all series `a₀ < a₁ <
--|   ... < aₙ` is unbounded, its Krull dimension is defined to be positive infinity.
-- `⊥` for the empty order is the supremum of no lengths in `WithBot ℕ∞`, as documented.
-- total

--| def Order.height.{u_1} {α : Type u_1} [Preorder α] (a : α) : ℕ∞
--|   The **height** of an element `a` in a preorder `α` is the supremum of the rightmost index of
--|   all relation series of `α` ordered by `<` and ending below or at `a`. In other words, it is
--|   the largest `n` such that there's a series `a₀ < a₁ < ... < aₙ = a` (or `∞` if there is no
--|   largest `n`).
-- total

--| def Order.coheight.{u_1} {α : Type u_1} [Preorder α] (a : α) : ℕ∞
--|   The **coheight** of an element `a` in a preorder `α` is the supremum of the rightmost index of
--|   all relation series of `α` ordered by `<` and beginning with `a`. In other words, it is the
--|   largest `n` such that there's a series `a = a₀ < a₁ < ... < aₙ` (or `∞` if there is no largest
--|   `n`).
--|
--|   The definition of `coheight` is via the `height` in the dual order, in order to easily
--|   transfer theorems between `height` and `coheight`. See `coheight_eq` for the definition with a
--|   series ordered by `<` and beginning with `a`.
-- total

/-! ## Tags of operations not declared in this module -/
