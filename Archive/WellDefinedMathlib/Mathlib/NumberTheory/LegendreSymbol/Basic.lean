import Mathlib.NumberTheory.LegendreSymbol.Basic
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedMathlib.Mathlib.FieldTheory.Minpoly.Basic
import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Well-definedness tags for `Mathlib.NumberTheory.LegendreSymbol.Basic`

Mirror of `Mathlib.NumberTheory.LegendreSymbol.Basic` (see `Archive/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.NumberTheory.LegendreSymbol.Basic`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def legendreSym (p : ℕ) [Fact (Nat.Prime p)] (a : ℤ) : ℤ
--|   The Legendre symbol of `a : ℤ` and a prime `p`, `legendreSym p a`, is an integer defined as
--|
--|   * `0` if `a` is `0` modulo `p`;
--|   * `1` if `a` is a nonzero square modulo `p`
--|   * `-1` otherwise.
--|
--|   Note the order of the arguments! The advantage of the order chosen here is that `legendreSym
--|   p` is a multiplicative function `ℤ → ℤ`.
-- `[Fact p.Prime]` is in the signature; the documented `0`/`1`/`-1` (square test) is honest
-- also for `p = 2`.
-- total

--| def legendreSym.hom (p : ℕ) [Fact (Nat.Prime p)] : ℤ →*₀ ℤ
--|   The Legendre symbol is a homomorphism of monoids with zero.
-- total

/-! ## Tags of operations not declared in this module -/
