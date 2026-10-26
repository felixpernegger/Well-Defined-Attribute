import FormalConjecturesForMathlib.NumberTheory.PisotNumber
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.LinearRecurrence
import WellDefinedMathlibNew.Mathlib.Algebra.Module.SpanRank
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlibNew.Mathlib.Analysis.Real.Sqrt
import WellDefinedMathlibNew.Mathlib.Basic.Complex.Basic
import WellDefinedMathlibNew.Mathlib.Data.Nat.Fib.Basic
import WellDefinedMathlibNew.Mathlib.FieldTheory.Minpoly.Basic
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import WellDefinedMathlibNew.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedMathlibNew.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
import WellDefinedMathlibNew.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.PisotNumber`

Mirror of `FormalConjecturesForMathlib.NumberTheory.PisotNumber` (see `old/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.PisotNumber`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def IsPisot (θ : ℝ) : Prop
--|   A **Pisot–Vijayaraghavan number** is a real algebraic integer `θ > 1` all of whose other
--|   conjugates lie strictly inside the complex unit disc: every root in `ℂ` of the minimal
--|   polynomial of `θ` over `ℚ`, except `θ` itself, has modulus `< 1`.
-- `IsIntegral ℤ θ` guards `minpoly ℚ θ` (junk `0` for transcendental `θ`).
-- total

/-! ## Tags of operations not declared in this module -/
