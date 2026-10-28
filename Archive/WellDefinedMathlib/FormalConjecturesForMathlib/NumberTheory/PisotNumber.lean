import FormalConjecturesForMathlib.NumberTheory.PisotNumber
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.LinearRecurrence
import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
import WellDefinedMathlib.Mathlib.Basic.Complex.Basic
import WellDefinedMathlib.Mathlib.Data.Nat.Fib.Basic
import WellDefinedMathlib.Mathlib.FieldTheory.Minpoly.Basic
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.PisotNumber`

Mirror of `FormalConjecturesForMathlib.NumberTheory.PisotNumber` (see `Archive/scripts/mirror.py`). The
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
