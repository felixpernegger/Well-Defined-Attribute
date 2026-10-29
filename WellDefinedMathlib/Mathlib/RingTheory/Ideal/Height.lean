module

public import Mathlib.RingTheory.Ideal.Height
import all Mathlib.RingTheory.Ideal.Height
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
public import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
public import WellDefinedMathlib.Mathlib.RingTheory.KrullDimension.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.RingTheory.Ideal.Height`

Mirror of `Mathlib.RingTheory.Ideal.Height` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.RingTheory.Ideal.Height`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Ideal.height.{u_1} {R : Type u_1} [CommRing R] (I : Ideal R) : ℕ∞
--|   The height of an ideal is defined as the infimum of the heights of its minimal prime ideals.
-- `height ⊤ = ⊤` is the honest infimum over no minimal primes.
-- total

/-! ## Tags of operations not declared in this module -/
