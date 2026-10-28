import LiveLeanTriathlonSorry.Mathlib.Algebra.Lie.HumphreysLemma
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Module.SpanRank
import WellDefinedMathlibNew.Mathlib.Algebra.Order.Round
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedMathlibNew.Mathlib.Dynamics.Newton
import WellDefinedMathlibNew.Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import WellDefinedMathlibNew.Mathlib.FieldTheory.Minpoly.Basic
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Determinant
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Trace

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Algebra.Lie.HumphreysLemma`

Mirror of `LiveLeanTriathlonSorry.Mathlib.Algebra.Lie.HumphreysLemma` (see `new/scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`LiveLeanTriathlonSorry.Mathlib.Algebra.Lie.HumphreysLemma`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def HumphreysLemma.eigenbasis.{u_1, u_2} {K : Type u_1} [Field K] [IsAlgClosed K]
--|    {V : Type u_2} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
--|    (s : Module.End K V) (hs : s.IsSemisimple) :
--|    Module.Basis ((i : K) × Fin (Module.finrank K ↥(s.eigenspace i))) K V
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined trusted {K : Type*} [Field K] [IsAlgClosed K] {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (s : Module.End K V) (hs : s.IsSemisimple) :
  HumphreysLemma.eigenbasis s hs if []

--| def HumphreysLemma.eigenbasisFintype.{u_1, u_2} {K : Type u_1} [Field K] [IsAlgClosed K]
--|    {V : Type u_2} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
--|    (s : Module.End K V) (hs : s.IsSemisimple) :
--|    Fintype ((μ : K) × Fin (Module.finrank K ↥(s.eigenspace μ)))
-- skip: a `Fintype` instance (as a `def`), proof-relevant only through its index type

--| def HumphreysLemma.eij.{u_1, u_2, u_3} {K : Type u_1} [Field K] {V : Type u_2}
--|    [AddCommGroup V] [Module K V] {ι : Type u_3} (b : Module.Basis ι K V) (i j : ι) :
--|    Module.End K V
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}
    (b : Module.Basis ι K V) (i j : ι) : HumphreysLemma.eij b i j if []

--| def HumphreysLemma.diagEnd.{u_1, u_2, u_3} {K : Type u_1} [Field K] {V : Type u_2}
--|    [AddCommGroup V] [Module K V] {ι : Type u_3} (b : Module.Basis ι K V) (c : ι → K) :
--|    Module.End K V
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}
    (b : Module.Basis ι K V) (c : ι → K) : HumphreysLemma.diagEnd b c if []

--| def HumphreysLemma.eijBasis.{u_1, u_2, u_3} {K : Type u_1} [Field K] {V : Type u_2}
--|    [AddCommGroup V] [Module K V] {ι : Type u_3} [Fintype ι] (b : Module.Basis ι K V) :
--|    Module.Basis (ι × ι) K (Module.End K V)
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}
    [Fintype ι] (b : Module.Basis ι K V) : HumphreysLemma.eijBasis b if []

--| abbrev HumphreysLemma.M.{u_1, u_2} {K : Type u_1} [Field K] {V : Type u_2} [AddCommGroup V]
--|    [Module K V] (A B : Submodule K (Module.End K V)) : Set (Module.End K V)
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (A B : Submodule K (Module.End K V)) : HumphreysLemma.M A B if []

/-! ## Tags of operations not declared in this module -/
