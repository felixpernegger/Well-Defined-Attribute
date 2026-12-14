module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import all Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.HausdorffDistance
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital`

The tags that can first be stated in
`Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def cfc.{u_3, u_4} {R : Type u_3} {A : Type u_4} {p : A → Prop} [CommSemiring R]
--|    [StarRing R] [MetricSpace R] [IsTopologicalSemiring R] [ContinuousStar R]
--|    [TopologicalSpace A] [Ring A] [StarRing A] [Algebra R A]
--|    [instCFC : ContinuousFunctionalCalculus R A p] (f : R → R) (a : A) : A
--|   This is the *continuous functional calculus* of an element `a : A` applied to bare functions.
--|   When either `a` does not satisfy the predicate `p` (i.e., `a` is not `IsStarNormal`,
--|   `IsSelfAdjoint`, or `0 ≤ a` when `R` is `ℂ`, `ℝ`, or `ℝ≥0`, respectively), or when `f : R → R`
--|   is not continuous on the spectrum of `a`, then `cfc f a` returns the junk value `0`.
--|
--|   This is the primary declaration intended for widespread use of the continuous functional
--|   calculus, and all the API applies to this declaration. For more information, see the module
--|   documentation for `Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital`.
declare_well_defined {R A : Type*} {p : A → Prop} [CommSemiring R] [StarRing R] [MetricSpace R]
    [IsTopologicalSemiring R] [ContinuousStar R] [TopologicalSpace A] [Ring A] [StarRing A]
    [Algebra R A] [ContinuousFunctionalCalculus R A p] (f : R → R) (a : A) :
    cfc f a if [p a, ContinuousOn f (spectrum R a)]

/-! ## Tags of operations not declared in this module -/
