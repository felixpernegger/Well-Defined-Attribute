module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import all Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital

/-!
# Well-definedness tags for `Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital`

Mirror of `Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def cfcₙHom.{u_1, u_2} {R : Type u_1} {A : Type u_2} {p : A → Prop} [CommSemiring R]
--|    [Nontrivial R] [StarRing R] [MetricSpace R] [IsTopologicalSemiring R]
--|    [ContinuousStar R] [NonUnitalRing A] [StarRing A] [TopologicalSpace A] [Module R A]
--|    [IsScalarTower R A A] [SMulCommClass R A A]
--|    [instCFCₙ : NonUnitalContinuousFunctionalCalculus R A p] {a : A} (ha : p a) :
--|    ContinuousMapZero (↑(quasispectrum R a)) R →⋆ₙₐ[R] A
--|   The non-unital star algebra homomorphism underlying an instance of the continuous functional
--|   calculus for non-unital algebras; a version for continuous functions on the quasispectrum.
--|
--|   In this case, the user must supply the fact that `a` satisfies the predicate `p`.
--|
--|   While `NonUnitalContinuousFunctionalCalculus` is stated in terms of these homomorphisms, in
--|   practice the user should instead prefer `cfcₙ` over `cfcₙHom`.
-- total

--| def cfcₙL.{u_1, u_2} {R : Type u_1} {A : Type u_2} {p : A → Prop} [CommSemiring R]
--|    [Nontrivial R] [StarRing R] [MetricSpace R] [IsTopologicalSemiring R]
--|    [ContinuousStar R] [NonUnitalRing A] [StarRing A] [TopologicalSpace A] [Module R A]
--|    [IsScalarTower R A A] [SMulCommClass R A A]
--|    [instCFCₙ : NonUnitalContinuousFunctionalCalculus R A p] {a : A} (ha : p a) :
--|    ContinuousMapZero (↑(quasispectrum R a)) R →L[R] A
--|   `cfcₙHom` bundled as a continuous linear map.
-- total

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

--| def cfcₙHomSuperset.{u_1, u_2} {R : Type u_1} {A : Type u_2} {p : A → Prop}
--|    [CommSemiring R] [Nontrivial R] [StarRing R] [MetricSpace R]
--|    [IsTopologicalSemiring R] [ContinuousStar R] [NonUnitalRing A] [StarRing A]
--|    [TopologicalSpace A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
--|    [instCFCₙ : NonUnitalContinuousFunctionalCalculus R A p] {a : A} (ha : p a)
--|    {s : Set R} (hs : quasispectrum R a ⊆ s) : ContinuousMapZero (↑s) R →⋆ₙₐ[R] A
--|   The composition of `cfcₙHom` with the natural embedding `C(s, R)₀ → C(quasispectrum R a, R)₀`
--|   whenever `quasispectrum R a ⊆ s`.
--|
--|   This is sometimes necessary in order to consider the same continuous functions applied to
--|   multiple distinct elements, with the added constraint that `cfcₙ` does not suffice. This can
--|   occur, for example, if it is necessary to use uniqueness of this continuous functional
--|   calculus. A practical example can be found in the proof of `CFC.posPart_negPart_unique`.
-- total

--| def cfcₙHom_of_cfcHom.{u_1, u_2} (R : Type u_1) {A : Type u_2} {p : A → Prop}
--|    [Semifield R] [StarRing R] [MetricSpace R] [IsTopologicalSemiring R]
--|    [ContinuousStar R] [Ring A] [StarRing A] [TopologicalSpace A] [Algebra R A]
--|    [ContinuousFunctionalCalculus R A p] {a : A} (ha : p a) :
--|    ContinuousMapZero (↑(quasispectrum R a)) R →⋆ₙₐ[R] A
--|   The non-unital continuous functional calculus obtained by restricting a unital calculus to
--|   functions that map zero to zero. This is an auxiliary definition and is not intended for use
--|   outside this file. The equality between the non-unital and unital calculi in this case is
--|   encoded in the lemma `cfcₙ_eq_cfc`.
-- skip: auxiliary definition (docstring: not intended for use outside this file)

/-! ## Tags of operations not declared in this module -/
