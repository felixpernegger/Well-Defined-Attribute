import FormalConjecturesForMathlib.NumberTheory.PisotNumber
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.LinearRecurrence
import WellDefinedOldMathlib.Mathlib.Algebra.Module.SpanRank
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.Roots
import WellDefinedOldMathlib.Mathlib.Analysis.Real.Sqrt
import WellDefinedOldMathlib.Mathlib.Basic.Complex.Basic
import WellDefinedOldMathlib.Mathlib.Data.Nat.Fib.Basic
import WellDefinedOldMathlib.Mathlib.FieldTheory.Minpoly.Basic
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import WellDefinedOldMathlib.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedOldMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
import WellDefinedOldMathlib.Mathlib.Topology.UniformSpace.Completion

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
