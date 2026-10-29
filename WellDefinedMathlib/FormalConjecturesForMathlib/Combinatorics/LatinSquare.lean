module

public import FormalConjecturesForMathlib.Combinatorics.LatinSquare
import all FormalConjecturesForMathlib.Combinatorics.LatinSquare
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Equiv
public import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Data.Matrix.Mul
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Span.Defs
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.LatinSquare`

Mirror of `FormalConjecturesForMathlib.Combinatorics.LatinSquare` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.LatinSquare`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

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
