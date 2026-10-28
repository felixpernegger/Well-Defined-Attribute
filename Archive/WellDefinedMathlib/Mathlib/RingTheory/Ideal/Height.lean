import Mathlib.RingTheory.Ideal.Height
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedMathlib.Mathlib.RingTheory.KrullDimension.Basic
import WellDefinedMathlib.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.RingTheory.Ideal.Height`

Mirror of `Mathlib.RingTheory.Ideal.Height` (see `Archive/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.RingTheory.Ideal.Height`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Ideal.height.{u_1} {R : Type u_1} [CommRing R] (I : Ideal R) : ℕ∞
--|   The height of an ideal is defined as the infimum of the heights of its minimal prime ideals.
-- `height ⊤ = ⊤` is the honest infimum over no minimal primes.
-- total

/-! ## Tags of operations not declared in this module -/
