import FormalConjecturesForMathlib.Combinatorics.LatinSquare
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Algebra.Equiv
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedMathlibNew.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedMathlibNew.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlibNew.Mathlib.Data.Matrix.Mul
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Span.Defs
import WellDefinedMathlibNew.Mathlib.Order.OrderIsoNat
import WellDefinedMathlibNew.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.LatinSquare`

Mirror of `FormalConjecturesForMathlib.Combinatorics.LatinSquare` (see `old/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.LatinSquare`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| instance instFintypeLatinSquare {n : ℕ} : Fintype (LatinSquare n)

--| abbrev IsTransversal {n : ℕ} (L : LatinSquare n) (σ : Fin n → Fin n) : Prop
--|   A transversal of a latin square `L` is a selection of one cell per row, given by a column-
--|   selector `σ`, such that the selected columns are all distinct and the symbols at the selected
--|   cells are all distinct.
-- total

--| abbrev IsNearTransversal {n : ℕ} (L : LatinSquare n) (ρ σ : Fin (n - 1) → Fin n) : Prop
--|   A near-transversal of a latin square `L` of order `n` is a selection of `n - 1` cells, given
--|   by a row-selector `ρ` and a column-selector `σ` (both `Fin (n - 1) → Fin n`), such that the
--|   selected rows are all distinct, the selected columns are all distinct, and the symbols at the
--|   selected cells are all distinct.
-- total

--| def numTransversals {n : ℕ} (L : LatinSquare n) : ℕ
--|   The number of transversals of a latin square `L`, defined as the cardinality of the type of
--|   column-selectors `σ : Fin n → Fin n` satisfying `IsTransversal L σ`.
-- `Fintype.card`.
-- total

/-! ## Tags of operations not declared in this module -/
