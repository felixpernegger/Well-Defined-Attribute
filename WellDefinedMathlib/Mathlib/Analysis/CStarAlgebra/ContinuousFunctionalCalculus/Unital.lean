module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import all Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GCDMonoid.Finset
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Hull
public import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
public import WellDefinedMathlib.Mathlib.Data.Finset.Sym
public import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Maps
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.HausdorffDistance
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital`

Mirror of `Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def cfcHom.{u_1, u_2} {R : Type u_1} {A : Type u_2} {p : A → Prop} [CommSemiring R]
--|    [StarRing R] [MetricSpace R] [IsTopologicalSemiring R] [ContinuousStar R]
--|    [TopologicalSpace A] [Ring A] [StarRing A] [Algebra R A]
--|    [instCFC : ContinuousFunctionalCalculus R A p] {a : A} (ha : p a) :
--|    C(↑(spectrum R a), R) →⋆ₐ[R] A
--|   The star algebra homomorphism underlying an instance of the continuous functional calculus; a
--|   version for continuous functions on the spectrum.
--|
--|   In this case, the user must supply the fact that `a` satisfies the predicate `p`, for
--|   otherwise it may be the case that no star algebra homomorphism exists. For instance if `R :=
--|   ℝ` and `a` is an element whose spectrum (in `ℂ`) is disjoint from `ℝ`, then `spectrum ℝ a = ∅`
--|   and so there can be no star algebra homomorphism between these spaces.
--|   …
-- total

--| def cfcL.{u_1, u_2} {R : Type u_1} {A : Type u_2} {p : A → Prop} [CommSemiring R]
--|    [StarRing R] [MetricSpace R] [IsTopologicalSemiring R] [ContinuousStar R]
--|    [TopologicalSpace A] [Ring A] [StarRing A] [Algebra R A]
--|    [instCFC : ContinuousFunctionalCalculus R A p] {a : A} (ha : p a) :
--|    C(↑(spectrum R a), R) →L[R] A
--|   `cfcHom` bundled as a continuous linear map.
-- total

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

--| def cfcUnits.{u_1, u_2} {R : Type u_1} {A : Type u_2} {p : A → Prop} [Semifield R]
--|    [StarRing R] [MetricSpace R] [IsTopologicalSemiring R] [ContinuousStar R]
--|    [TopologicalSpace A] [Ring A] [StarRing A] [Algebra R A]
--|    [ContinuousFunctionalCalculus R A p] [ContinuousInv₀ R] (f : R → R) (a : A)
--|    (hf' : ∀ x ∈ spectrum R a, f x ≠ 0)
--|    (hf : ContinuousOn f (spectrum R a) := by cfc_cont_tac) (ha : p a := by cfc_tac) :
--|    Aˣ
--|   Bundle `cfc f a` into a unit given a proof that `f` is nonzero on the spectrum of `a`.
-- total

--| def cfcHomSuperset.{u_1, u_2} {R : Type u_1} {A : Type u_2} {p : A → Prop}
--|    [CommSemiring R] [StarRing R] [MetricSpace R] [IsTopologicalSemiring R]
--|    [ContinuousStar R] [Ring A] [StarRing A] [TopologicalSpace A] [Algebra R A]
--|    [instCFC : ContinuousFunctionalCalculus R A p] {a : A} (ha : p a) {s : Set R}
--|    (hs : spectrum R a ⊆ s) : C(↑s, R) →⋆ₐ[R] A
--|   The composition of `cfcHom` with the natural embedding `C(s, R) → C(spectrum R a, R)` whenever
--|   `spectrum R a ⊆ s`.
--|
--|   This is sometimes necessary in order to consider the same continuous functions applied to
--|   multiple distinct elements, with the added constraint that `cfc` does not suffice. This can
--|   occur, for example, if it is necessary to use uniqueness of this continuous functional
--|   calculus.
-- total

/-! ## Tags of operations not declared in this module -/
