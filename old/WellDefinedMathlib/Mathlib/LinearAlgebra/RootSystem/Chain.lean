import Mathlib.LinearAlgebra.RootSystem.Chain
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Eval
import WellDefinedMathlib.Mathlib.Algebra.Order.Floor.Defs
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Derivative
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlib.Mathlib.CategoryTheory.Functor.Basic
import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlib.Mathlib.Data.Nat.Totient
import WellDefinedMathlib.Mathlib.GroupTheory.Exponent
import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedMathlib.Mathlib.RingTheory.KrullDimension.Basic
import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.RootSystem.Chain`

Mirror of `Mathlib.LinearAlgebra.RootSystem.Chain` (see `old/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.LinearAlgebra.RootSystem.Chain`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def RootPairing.chainTopCoeff.{u_1, u_2, u_3, u_4} {ι : Type u_1} {R : Type u_2}
--|    {M : Type u_3} {N : Type u_4} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
--|    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
--|    {P : RootPairing ι R M N} [P.IsCrystallographic] (i j : ι) : ℕ
--|   If `α = P.root i` and `β = P.root j` are linearly independent, this is the value `p ≥ 0` where
--|   `β - q • α, ..., β - α, β, β + α, ..., β + p • α` is the `α`-chain through `β`.
--|
--|   In the absence of linear independence, it takes a junk value.
declare_well_defined {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (i j : ι) :
    P.chainTopCoeff i j if LinearIndependent R ![P.root i, P.root j]

--| def RootPairing.chainBotCoeff.{u_1, u_2, u_3, u_4} {ι : Type u_1} {R : Type u_2}
--|    {M : Type u_3} {N : Type u_4} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
--|    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
--|    {P : RootPairing ι R M N} [P.IsCrystallographic] (i j : ι) : ℕ
--|   If `α = P.root i` and `β = P.root j` are linearly independent, this is the value `q ≥ 0` where
--|   `β - q • α, ..., β - α, β, β + α, ..., β + p • α` is the `α`-chain through `β`.
--|
--|   In the absence of linear independence, it takes a junk value.
declare_well_defined {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (i j : ι) :
    P.chainBotCoeff i j if LinearIndependent R ![P.root i, P.root j]

--| def RootPairing.chainTopIdx.{u_1, u_2, u_3, u_4} {ι : Type u_1} {R : Type u_2}
--|    {M : Type u_3} {N : Type u_4} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
--|    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
--|    {P : RootPairing ι R M N} [P.IsCrystallographic] (i j : ι) : ι
--|   If `α = P.root i` and `β = P.root j` are linearly independent, this is the index of the root
--|   `β + p • α` where `β - q • α, ..., β - α, β, β + α, ..., β + p • α` is the `α`-chain through
--|   `β`.
--|
--|   In the absence of linear independence, it takes a junk value.
declare_well_defined {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (i j : ι) :
    P.chainTopIdx i j if LinearIndependent R ![P.root i, P.root j]

--| def RootPairing.chainBotIdx.{u_1, u_2, u_3, u_4} {ι : Type u_1} {R : Type u_2}
--|    {M : Type u_3} {N : Type u_4} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
--|    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
--|    {P : RootPairing ι R M N} [P.IsCrystallographic] (i j : ι) : ι
--|   If `α = P.root i` and `β = P.root j` are linearly independent, this is the index of the root
--|   `β - q • α` where `β - q • α, ..., β - α, β, β + α, ..., β + p • α` is the `α`-chain through
--|   `β`.
--|
--|   In the absence of linear independence, it takes a junk value.
declare_well_defined {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (i j : ι) :
    P.chainBotIdx i j if LinearIndependent R ![P.root i, P.root j]

/-! ## Tags of operations not declared in this module -/
