module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
public import WellDefinedMathlib.Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# Well-definedness tags for `Mathlib.RingTheory.PowerSeries.Inverse`

The tags that can first be stated in `Mathlib.RingTheory.PowerSeries.Inverse` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def PowerSeries.invOfUnit.{u_1} {R : Type u_1} [Ring R] (φ : PowerSeries R) (u : Rˣ) :
--|    PowerSeries R
--|   A formal power series is invertible if the constant coefficient is invertible.
-- An inverse of `φ` only if `u` is its constant coefficient (`mul_invOfUnit`); undocumented.
declare_well_defined {R : Type*} [Ring R] (φ : PowerSeries R) (u : Rˣ) :
  PowerSeries.invOfUnit φ u if PowerSeries.constantCoeff φ = ↑u

--| abbrev PowerSeries.inv.{u_2} {k : Type u_2} [Field k] : PowerSeries k → PowerSeries k
--|   The inverse 1/f of a power series f defined over a field
-- As `a⁻¹` in a field: no inverse without an invertible constant coefficient
-- (`X⁻¹ = 0`, `PowerSeries.inv_eq_zero`).
declare_well_defined {k : Type*} [Field k] (φ : PowerSeries k) :
  PowerSeries.inv φ if PowerSeries.constantCoeff φ ≠ 0

--| def PowerSeries.Unit_of_divided_by_X_pow_order.{u_2} {k : Type u_2} [Field k]
--|    (f : PowerSeries k) : (PowerSeries k)ˣ
--|   `Unit_of_divided_by_X_pow_order` is the unit power series obtained by dividing a non-zero
--|   power series by the largest power of `X` that divides it.
-- Undocumented `1` for `f = 0` (`Unit_of_divided_by_X_pow_order_zero`); the docstring
-- speaks of a non-zero power series.
declare_well_defined {k : Type*} [Field k] (f : PowerSeries k) :
  PowerSeries.Unit_of_divided_by_X_pow_order f if f ≠ 0

/-! ## Tags of operations not declared in this module -/
