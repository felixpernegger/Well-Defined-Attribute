import Mathlib.RingTheory.Ideal.Height
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Module.SpanRank
import WellDefinedMathlibNew.Mathlib.Algebra.MvPolynomial.Rename
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlibNew.Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlibNew.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlibNew.Mathlib.Data.Nat.Factorization.Defs
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import WellDefinedMathlibNew.Mathlib.Order.UpperLower.Closure
import WellDefinedMathlibNew.Mathlib.RingTheory.KrullDimension.Basic
import WellDefinedMathlibNew.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import WellDefinedMathlibNew.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.RingTheory.Ideal.Height`

Mirror of `Mathlib.RingTheory.Ideal.Height` (see `new/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.RingTheory.Ideal.Height`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Ideal.height.{u_1} {R : Type u_1} [CommRing R] (I : Ideal R) : ℕ∞
--|   The height of an ideal is defined as the infimum of the heights of its minimal prime ideals.
-- `height ⊤ = ⊤` is the honest infimum over no minimal primes.
-- total

/-! ## Tags of operations not declared in this module -/
