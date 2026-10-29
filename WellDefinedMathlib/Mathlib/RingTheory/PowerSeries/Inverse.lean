module

public import Mathlib.RingTheory.PowerSeries.Inverse
import all Mathlib.RingTheory.PowerSeries.Inverse
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Derivative
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.Data.Matrix.Basis
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.Fin
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
public import WellDefinedMathlib.Mathlib.RingTheory.Jacobson.Radical
public import WellDefinedMathlib.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.PowerSeries.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.RingTheory.PowerSeries.Inverse`

Mirror of `Mathlib.RingTheory.PowerSeries.Inverse` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.RingTheory.PowerSeries.Inverse`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def PowerSeries.inv.aux.{u_1} {R : Type u_1} [Ring R] : R → PowerSeries R → PowerSeries R
--|   Auxiliary function used for computing inverse of a power series
-- skip: implementation detail of `PowerSeries.inv` and `invOfUnit`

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

--| def PowerSeries.firstUnitCoeff.{u_2} {k : Type u_2} [Field k] {f : PowerSeries k}
--|    (hf : f ≠ 0) : kˣ
--|   `firstUnitCoeff` is the non-zero coefficient whose index is `f.order`, seen as a unit of the
--|   field. It is obtained using `divided_by_X_pow_order`, defined in `PowerSeries.Order`.
-- The proof argument guards `f ≠ 0`.
-- total

--| def PowerSeries.Inv_divided_by_X_pow_order.{u_2} {k : Type u_2} [Field k]
--|    {f : PowerSeries k} (hf : f ≠ 0) : PowerSeries k
--|   `Inv_divided_by_X_pow_order` is the inverse of the element obtained by diving a non-zero power
--|   series by the largest power of `X` dividing it. Useful to create a term of type `Units`, done
--|   in `Unit_divided_by_X_pow_order`
-- The proof argument guards `f ≠ 0`.
-- total

--| def PowerSeries.Unit_of_divided_by_X_pow_order.{u_2} {k : Type u_2} [Field k]
--|    (f : PowerSeries k) : (PowerSeries k)ˣ
--|   `Unit_of_divided_by_X_pow_order` is the unit power series obtained by dividing a non-zero
--|   power series by the largest power of `X` that divides it.
-- Undocumented `1` for `f = 0` (`Unit_of_divided_by_X_pow_order_zero`); the docstring
-- speaks of a non-zero power series.
declare_well_defined {k : Type*} [Field k] (f : PowerSeries k) :
  PowerSeries.Unit_of_divided_by_X_pow_order f if f ≠ 0

--| instance PowerSeries.instStrongNormalizationMonoid.{u_2} {k : Type u_2} [Field k] :
--|    StrongNormalizationMonoid (PowerSeries k)

--| def PowerSeries.residueFieldOfPowerSeries.{u_2} {k : Type u_2} [Field k] :
--|    IsLocalRing.ResidueField (PowerSeries k) ≃+* k
--|   The ring isomorphism between the residue field of the ring of power series valued in a field
--|   `K` and `K` itself.
-- total

/-! ## Tags of operations not declared in this module -/
