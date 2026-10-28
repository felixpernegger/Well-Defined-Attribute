import Mathlib.RingTheory.Ideal.Height
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Module.SpanRank
import WellDefinedOldMathlib.Mathlib.Algebra.MvPolynomial.Rename
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.Roots
import WellDefinedOldMathlib.Mathlib.Data.Nat.Choose.Central
import WellDefinedOldMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedOldMathlib.Mathlib.Data.Nat.Factorization.Defs
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import WellDefinedOldMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedOldMathlib.Mathlib.RingTheory.KrullDimension.Basic
import WellDefinedOldMathlib.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import WellDefinedOldMathlib.Mathlib.Topology.Defs.Filter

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
