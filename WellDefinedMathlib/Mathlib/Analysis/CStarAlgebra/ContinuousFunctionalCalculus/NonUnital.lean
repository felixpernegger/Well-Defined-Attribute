module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import all Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital

/-!
# Well-definedness tags for `Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital`

The tags that can first be stated in
`Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def cfcₙ.{u_3, u_4} {R : Type u_3} {A : Type u_4} {p : A → Prop} [CommSemiring R]
--|    [Nontrivial R] [StarRing R] [MetricSpace R] [IsTopologicalSemiring R]
--|    [ContinuousStar R] [NonUnitalRing A] [StarRing A] [TopologicalSpace A] [Module R A]
--|    [IsScalarTower R A A] [SMulCommClass R A A]
--|    [instCFCₙ : NonUnitalContinuousFunctionalCalculus R A p] (f : R → R) (a : A) : A
--|   This is the *continuous functional calculus* of an element `a : A` in a non-unital algebra
--|   applied to bare functions.  When either `a` does not satisfy the predicate `p` (i.e., `a` is
--|   not `IsStarNormal`, `IsSelfAdjoint`, or `0 ≤ a` when `R` is `ℂ`, `ℝ`, or `ℝ≥0`, respectively),
--|   or when `f : R → R` is not continuous on the quasispectrum of `a` or `f 0 ≠ 0`, then `cfcₙ f
--|   a` returns the junk value `0`.
--|
--|   This is the primary declaration intended for widespread use of the continuous functional
--|   …
declare_well_defined {R A : Type*} {p : A → Prop} [CommSemiring R] [Nontrivial R] [StarRing R]
    [MetricSpace R] [IsTopologicalSemiring R] [ContinuousStar R] [NonUnitalRing A] [StarRing A]
    [TopologicalSpace A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [NonUnitalContinuousFunctionalCalculus R A p] (f : R → R) (a : A) :
    cfcₙ f a if [p a, ContinuousOn f (quasispectrum R a), f 0 = 0]

/-! ## Tags of operations not declared in this module -/
