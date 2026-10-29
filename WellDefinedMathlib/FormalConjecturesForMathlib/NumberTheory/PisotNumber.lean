module

public import FormalConjecturesForMathlib.NumberTheory.PisotNumber
import all FormalConjecturesForMathlib.NumberTheory.PisotNumber
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.LinearRecurrence
public import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
public import WellDefinedMathlib.Mathlib.Basic.Complex.Basic
public import WellDefinedMathlib.Mathlib.Data.Nat.Fib.Basic
public import WellDefinedMathlib.Mathlib.FieldTheory.Minpoly.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.PisotNumber`

Mirror of `FormalConjecturesForMathlib.NumberTheory.PisotNumber` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.PisotNumber`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def IsPisot (θ : ℝ) : Prop
--|   A **Pisot–Vijayaraghavan number** is a real algebraic integer `θ > 1` all of whose other
--|   conjugates lie strictly inside the complex unit disc: every root in `ℂ` of the minimal
--|   polynomial of `θ` over `ℚ`, except `θ` itself, has modulus `< 1`.
-- `IsIntegral ℤ θ` guards `minpoly ℚ θ` (junk `0` for transcendental `θ`).
-- total

/-! ## Tags of operations not declared in this module -/
