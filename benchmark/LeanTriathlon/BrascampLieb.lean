/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib.LinearAlgebra.FreeModule.Determinant
import Mathlib.Tactic.Attr.Register
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import LiveLeanTriathlonSorry.Mathlib.Analysis.Normed.Operator.LinearIsometry
import LiveLeanTriathlonSorry.Util.Attributes
import LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.PosDef
import LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.SingularValue
import LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.GramMatrix
import LiveLeanTriathlonSorry.Mathlib.LinearAlgebra.Matrix.Hermitian
import LiveLeanTriathlonSorry.Mathlib.Order.Interval.Finset.Defs
import LiveLeanTriathlonSorry.Mathlib.Algebra.BigOperators.Fin
import LiveLeanTriathlonSorry.Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.PiL2
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/LeanTriathlon/BrascampLieb.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `BrascampLieb`

Mirrored from `LiveLeanTriathlonSorry/BrascampLieb/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Background

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] {n} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (hn : Module.finrank 𝕜 E = n) [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (α : NNReal) (l : E →ₗ[𝕜] F)

-- order: the type of `hn : Module.finrank 𝕜 E = n` needs `Module.rank 𝕜 E < ℵ₀`, but upstream's
-- `variable` line binds `[FiniteDimensional 𝕜 E]` only after `hn`, and a parameter's type may only
-- assume the earlier ones. Harmless: every instantiation has the instance (old did not check the
-- parameters of definitions; the uses in `upperBound` are finite-dimensional).
@[well_defined if [Module.rank 𝕜 E < Cardinal.aleph0]
  by all_goals try wd_conds]
noncomputable def EssRankAux :=
  Finset.univ.filter (fun i ↦ (α : ℝ) < l.singularValuesFin' hn i)

-- order: as `EssRankAux` (`hn` is bound before `[FiniteDimensional 𝕜 E]`).
@[well_defined if [Module.rank 𝕜 E < Cardinal.aleph0,
    well_defined% (LinearMap.EssRankAux hn α l)]
  by all_goals try wd_conds]
noncomputable def EssentialRank : ℕ := Finset.card <| l.EssRankAux hn α

-- port: some conditions below did not re-elaborate in the old design; checked.
-- port: the type of `hm` needs `Module.rank 𝕜 W < ℵ₀` (a submodule of a finite-dimensional space).
@[well_defined if [Module.rank 𝕜 ↥W < Cardinal.aleph0,
    well_defined% (LinearMap.EssentialRank.{u_1, u_2, u_3} (𝕜 := 𝕜) (E := ↥W) (F := F) (n := m) hm α (l.domRestrict W))]
  by all_goals first | wd_conds | exact Module.rank_lt_aleph0 _ _]
noncomputable def EssentialRankRestrict {m} (W : Submodule 𝕜 E)
    (hm : Module.finrank 𝕜 W = m) : ℕ :=
  (l.domRestrict W).EssentialRank hm α

end LinearMap

namespace BrascampLieb

structure Datum {J : Type*} [Fintype J]
    (E : Type*) [AddCommGroup E] [Module ℝ E]
    (F : J → Type*) [(i : J) → AddCommGroup (F i)] [(i : J) → Module ℝ (F i)]
  where
  map : (j : J) → E →ₗ[ℝ] (F j)
  weight : J → NNReal

@[well_defined if [Module.rank ℝ ↥W < Cardinal.aleph0,
    ∀ (x : J), Membership.mem (γ := Finset J) Finset.univ x → well_defined% (LinearMap.EssentialRankRestrict (α x) (D.map (F := F) x) W hm)]
  -- port: the type of `hm` needs `Module.rank ℝ W < ℵ₀` (a submodule of a finite-dimensional space).
  by all_goals first | wd_conds | exact Module.rank_lt_aleph0 _ _]
noncomputable def Datum.AcuityWithin {J : Type*} [Fintype J] {E : Type*} {F : J → Type*} {m}
    [NormedAddCommGroup E] [(i : J) → NormedAddCommGroup (F i)]
    [InnerProductSpace ℝ E] [(i : J) → InnerProductSpace ℝ (F i)]
    [FiniteDimensional ℝ E] [(i : J) → FiniteDimensional ℝ (F i)]
    (D : Datum E F) (α : J → NNReal) (W : Submodule ℝ E) (hm : Module.finrank ℝ W = m) : NNReal :=
  ∑ j, D.weight j * (D.map j).EssentialRankRestrict (α j) W hm

@[well_defined if [∀ (x : J), Membership.mem (γ := Finset J) Finset.univ x → Module.rank ℝ (F x) < Cardinal.aleph0]
  by all_goals try wd_conds]
noncomputable abbrev Datum.Acuity {J : Type*} [Fintype J]
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : J → Type*} [(i : J) → AddCommGroup (F i)] [(i : J) → Module ℝ (F i)]
    (D : Datum E F) : NNReal :=
  ∑ j, D.weight j * Module.finrank ℝ (F j)

-- port: some conditions below did not re-elaborate in the old design; checked.
@[well_defined if [∀ (W : Submodule ℝ E), Module.rank ℝ ↥W < Cardinal.aleph0,
    ∀ {m : ℕ} (W : Submodule ℝ E), Module.finrank.{0, u_2} ℝ ↥W = m → Module.rank ℝ ↥W < Cardinal.aleph0,
    ∀ {m : ℕ} (W : Submodule ℝ E) (hm : Module.finrank.{0, u_2} ℝ ↥W = m), well_defined% (D.AcuityWithin (F := F) α W hm)]
  by all_goals try wd_conds]
noncomputable def Datum.IsMetricPercep {J : Type*} [Fintype J] {E : Type*} {F : J → Type*}
    [NormedAddCommGroup E] [(i : J) → NormedAddCommGroup (F i)]
    [InnerProductSpace ℝ E] [(i : J) → InnerProductSpace ℝ (F i)]
    [FiniteDimensional ℝ E] [(i : J) → FiniteDimensional ℝ (F i)]
    (D : Datum E F) (α : J → NNReal) (β : NNReal) :=
  ∀ {m} (W : Submodule ℝ E) (hm : Module.finrank ℝ W = m),
    Module.finrank ℝ W ≤ D.AcuityWithin α W hm + β

structure locDatum {J : Type*} [Fintype J]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : J → Type*) [(j : J) → AddCommGroup (F j)] [(j : J) → Module ℝ (F j)]
  extends Datum E F where
  loc : E →ₗ[ℝ] E
  pos_loc : LinearMap.IsPosDef loc

structure locRegDatum {J : Type*} [Fintype J]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : J → Type*) [(j : J) → NormedAddCommGroup (F j)] [(j : J) → InnerProductSpace ℝ (F j)]
  extends locDatum E F where
  reg : (j : J) → F j →ₗ[ℝ] F j
  pos_reg: (j : J) → LinearMap.IsPosDef (reg j)

lemma loc_c_PosDef {J : Type*} [Fintype J]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : J → Type*} [(j : J) → NormedAddCommGroup (F j)]
    [(j : J) → InnerProductSpace ℝ (F j)] [(j : J) → FiniteDimensional ℝ (F j)]
    (D : locDatum E F) (A : (j : J) → (F j) →ₗ[ℝ] (F j))
    (hA : (j : J) → LinearMap.IsPosDef (A j)) :
    (D.loc + ∑ j, (D.weight j : ℝ) • ((D.map j).adjoint ∘ₗ A j ∘ₗ D.map j)).IsPosDef := sorry

-- port: some conditions below did not re-elaborate in the old design; checked.
@[well_defined if [∀ (j : J), (A j).IsPositive → FiniteDimensional.{0, u_3} ℝ (F j),
    ∀ (x : J), Membership.mem (γ := Finset J) Finset.univ x → Module.Free.{0, u_3} ℝ (F x) ∧ Module.Finite.{0, u_3} ℝ (F x),
    Module.Free ℝ E,
    Module.Finite ℝ E,
    -- port: the elided proof `⋯` of the dumped condition written out (as in the body).
    (⟨LinearMap.det (D.loc + ∑ j, (D.weight j : ℝ) • ((D.map j).adjoint ∘ₗ A j ∘ₗ D.map j)),
      (loc_c_PosDef D A hA).det_pos.le⟩ : NNReal) ≠ (0 : NNReal)]
  by all_goals try wd_conds]
noncomputable abbrev loc_constant_g_of {J : Type*} [Fintype J]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : J → Type*} [(j : J) → NormedAddCommGroup (F j)]
    [(j : J) → InnerProductSpace ℝ (F j)] [(j : J) → FiniteDimensional ℝ (F j)]
    (D : locDatum E F) (A : (j : J) → (F j) →ₗ[ℝ] (F j))
    (hA : (j : J) → LinearMap.IsPosDef (A j)) : NNReal :=
  NNReal.sqrt ((∏ j : J, ⟨(A j).det, by classical exact (hA j).1.det_nonneg⟩ ^ (D.weight j : ℝ)) /
    ⟨LinearMap.det <| D.loc + ∑ j, (D.weight j : ℝ) • ((D.map j).adjoint ∘ₗ A j ∘ₗ D.map j),
    (loc_c_PosDef D A hA).det_pos.le⟩)

-- port: some conditions below did not re-elaborate in the old design; checked.
@[well_defined if [∀ (A : (j : J) → F j →ₗ[ℝ] F j) (j : J), (A j).IsPositive → FiniteDimensional.{0, u_3} ℝ (F j),
    ∀ (A : { A : (j : J) → F j →ₗ[ℝ] F j // ∀ (j : J), (A j).IsPosDef ∧ A j ≤ D.reg (F := F) j }), well_defined% (BrascampLieb.loc_constant_g_of (F := F) (D.tolocDatum (F := F)) (↑A : (j : J) → F j →ₗ[ℝ] F j) (fun j ↦ (A.prop j).1))]
  -- port: instances, and the positivity of the determinant (`loc_c_PosDef`).
  by
    all_goals repeat' first
      | infer_instance
      | (show (_ : NNReal) ≠ 0
         intro h
         exact (loc_c_PosDef _ _ fun j => (A.prop j).1).det_pos.ne' (congrArg Subtype.val h))
      | refine ⟨?_, ?_⟩
      | intro _]
noncomputable abbrev loc_reg_constant_g {J : Type*} [Fintype J] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : J → Type*}
    [(j : J) → NormedAddCommGroup (F j)] [(j : J) → InnerProductSpace ℝ (F j)]
    [(j : J) → FiniteDimensional ℝ (F j)] (D : locRegDatum E F) : ENNReal :=
  iSup <| fun A : {A : (j : J) → F j →ₗ[ℝ] F j // ∀ j,
    LinearMap.IsPosDef (A j) ∧ A j ≤ D.reg j } ↦
    loc_constant_g_of D.tolocDatum A (fun j ↦ (A.prop j).1)

end BrascampLieb

namespace BrascampLieb

variable {J E F : Type*} {n m} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (hn : Module.finrank ℝ E = n) [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] (hm : Module.finrank ℝ F = m) [FiniteDimensional ℝ F] {α : NNReal}

open EuclideanSpace

-- Needed for def

omit [FiniteDimensional ℝ F] in
lemma greedy_index_set_exists {d : ℕ} (hα : 0 < α)
    (ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] F) : ∃ I : Finset (Fin d),
    (∀ i ∈ I, Metric.infDist (ℓ (single i 1)) (ℓ '' Submodule.span ℝ (basisFun (Fin d) ℝ ''
      (I ∩ Finset.Ioi i))) ≥ α / NNReal.sqrt d) ∧ (∀ i, Metric.infDist (ℓ (single i (1 : ℝ)))
      (ℓ '' Submodule.span ℝ (basisFun (Fin d) ℝ '' (I ∩ Finset.Ici i))) < α / NNReal.sqrt d) := by sorry

omit [FiniteDimensional ℝ F] in
@[well_defined if [∀ (I : Finset (Fin d)), ∀ i ∈ I, Set.Nonempty (α := F) ((⇑ℓ : EuclideanSpace ℝ (Fin d) → F) '' (↑(Submodule.span ℝ ((⇑(EuclideanSpace.basisFun (Fin d) ℝ) : Fin d → EuclideanSpace ℝ (Fin d)) '' ((↑I : Set (Fin d)) ∩ (↑(Finset.Ioi i) : Set (Fin d))))) : Set (EuclideanSpace ℝ (Fin d)))),
    ∀ (I : Finset (Fin d)), ∀ i ∈ I, (↑((NNReal.sqrt : NNReal → NNReal) (↑d : NNReal)) : ℝ) ≠ (0 : ℝ),
    ∀ (I : Finset (Fin d)), (∀ i ∈ I, Metric.infDist (α := F) ((ℓ : EuclideanSpace ℝ (Fin d) → F) (EuclideanSpace.single i (1 : ℝ)) : F) ((⇑ℓ : EuclideanSpace ℝ (Fin d) → F) '' (↑(Submodule.span ℝ ((⇑(EuclideanSpace.basisFun (Fin d) ℝ) : Fin d → EuclideanSpace ℝ (Fin d)) '' ((↑I : Set (Fin d)) ∩ (↑(Finset.Ioi i) : Set (Fin d))))) : Set (EuclideanSpace ℝ (Fin d))) : Set F) ≥ (↑α : ℝ) / (↑((NNReal.sqrt : NNReal → NNReal) (↑d : NNReal)) : ℝ)) → ∀ (i : Fin d), Set.Nonempty (α := F) ((⇑ℓ : EuclideanSpace ℝ (Fin d) → F) '' (↑(Submodule.span ℝ ((⇑(EuclideanSpace.basisFun (Fin d) ℝ) : Fin d → EuclideanSpace ℝ (Fin d)) '' ((↑I : Set (Fin d)) ∩ (↑(Finset.Ici i) : Set (Fin d))))) : Set (EuclideanSpace ℝ (Fin d)))),
    ∀ (I : Finset (Fin d)), (∀ i ∈ I, Metric.infDist (α := F) ((ℓ : EuclideanSpace ℝ (Fin d) → F) (EuclideanSpace.single i (1 : ℝ)) : F) ((⇑ℓ : EuclideanSpace ℝ (Fin d) → F) '' (↑(Submodule.span ℝ ((⇑(EuclideanSpace.basisFun (Fin d) ℝ) : Fin d → EuclideanSpace ℝ (Fin d)) '' ((↑I : Set (Fin d)) ∩ (↑(Finset.Ioi i) : Set (Fin d))))) : Set (EuclideanSpace ℝ (Fin d))) : Set F) ≥ (↑α : ℝ) / (↑((NNReal.sqrt : NNReal → NNReal) (↑d : NNReal)) : ℝ)) → (↑((NNReal.sqrt : NNReal → NNReal) (↑d : NNReal)) : ℝ) ≠ (0 : ℝ)]
  by all_goals try wd_conds]
noncomputable def greedy_index_set {d : ℕ} (hα : 0 < α)
    (ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] F) : Finset (Fin d) :=
  greedy_index_set_exists hα ℓ|>.choose

end BrascampLieb

end Background

section Main

namespace BrascampLieb

open EuclideanSpace in

@[AMS 26]
theorem upperBound {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : J → Type*} [(j : J) → NormedAddCommGroup (F j)]
    [(j : J) → InnerProductSpace ℝ (F j)] [(j : J) → FiniteDimensional ℝ (F j)]
    (hE : Module.finrank ℝ E ≠ 0)
    (D : locRegDatum E F) (α : J → NNReal) (β : NNReal) (hα : ∀ i, 0 < α i)
    (hP : D.IsMetricPercep α β)
    (hS : ∀ j : J, (D.map j).EssentialRank rfl (α j) = Module.finrank ℝ (F j)) :
    let M_max := (D.loc + ∑ j, (D.weight j) • (D.map j).adjoint ∘ₗ (D.reg j) ∘ₗ (D.map j))
    loc_reg_constant_g D ≤
      (Module.finrank ℝ E : NNReal)^(D.Acuity / 2 : ℝ) *
      (∏ j, (D.weight j)^(- (D.weight j : ℝ) * Module.finrank ℝ (F j) / 2)) *
      (∏ j, (α j)^(- (D.weight j : ℝ) * Module.finrank ℝ (F j))) *
      ‖M_max.toContinuousLinearMap‖₊^((D.Acuity.toReal - Module.finrank ℝ E + β) / 2) *
      ‖(D.loc.equivOfDetNeZero D.pos_loc.2).symm.toContinuousLinearMap‖₊^(β.toReal / 2) := by sorry

#well_defined_obligations upperBound
-- tool: context pruning drops the `FiniteDimensional` instances, which the obligations need.
set_option well_defined.pruneContext false in
attribute [well_defined by
  -- Everything is finite-dimensional. (The `iSup` in `ℝ≥0∞` is total since the complete-lattice
  -- tags, so its nonemptiness and boundedness are no longer obligations.)
  all_goals repeat' first
    | exact Module.rank_lt_aleph0 _ _
    | infer_instance
    | trivial
    | exact two_ne_zero
    | -- The determinant in the denominator of `loc_constant_g_of` is positive (`loc_c_PosDef`).
      (show (_ : NNReal) ≠ 0
       intro h
       rename_i A
       exact (loc_c_PosDef _ _ fun j => (A.prop j).1).det_pos.ne' (congrArg Subtype.val h))
    | refine ⟨?_, ?_⟩
    | intro _
  ] upperBound

end BrascampLieb

end Main
