/-
Copyright (c) 2025 Kalle Kytölä. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kalle Kytölä and Numina team
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic
public import LiveLeanTriathlonSorry.Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma evariance_eq_eLpNorm_two_sq_of_mean_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (Z_zeromean : ∫ ω, Z ω ∂P = 0) :
    eVar[Z; P] = (eLpNorm Z 2 P)^2 := by
  -- WellDefined: proof broken by the Mathlib bump (v4.35.0-rc2), sorried.
  sorry

lemma eLpNorm_two_eq_evariance_pow_half_of_mean_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (Z_zeromean : ∫ ω, Z ω ∂P = 0) :
    (eLpNorm Z 2 P) = (eVar[Z; P]) ^ (2⁻¹ : ℝ) := by
  apply ENNReal.injective_sq
  simp [evariance_eq_eLpNorm_two_sq_of_mean_zero Z_zeromean]

variable [IsProbabilityMeasure P]

lemma ProbabilityTheory.variance_truncated_le {Z : Ω → ℝ}
    (Z_mble : AEStronglyMeasurable Z P) (Z_sqint : MemLp Z 2 P) {A : Set Ω}
    (A_mble : NullMeasurableSet A P) :
    Var[Set.indicator A Z; P] ≤ ∫ ω, Z ω^2 ∂P := by
  -- WellDefined: proof broken by the Mathlib bump (v4.35.0-rc2), sorried.
  sorry

lemma MeasureTheory.lintegral_pow_eq_top_of_not_memLp
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Z : α → ℝ} (Z_mble : AEStronglyMeasurable Z μ) (hZ : ¬ MemLp Z 2 μ) :
    ∫⁻ a, ENNReal.ofReal |Z a|^2 ∂μ = ∞ := by
  -- WellDefined: proof broken by the Mathlib bump (v4.35.0-rc2), sorried.
  sorry

omit [IsProbabilityMeasure P] in
lemma ProbabilityTheory.tendsto_lintegral_truncated_pow_atTop_of_not_memLp
    {Z : Ω → ℝ} (Z_mble : Measurable Z) (hZ : ¬ MemLp Z 2 P) :
    Tendsto (fun b ↦ ∫⁻ ω, ENNReal.ofReal (Set.indicator {ω | |Z ω| ≤ b} |Z| ω)^2 ∂P)
        atTop (𝓝 ∞) := by
  have normsq_Z_infty : ∫⁻ ω, ENNReal.ofReal |Z ω|^2 ∂P = ∞ :=
    MeasureTheory.lintegral_pow_eq_top_of_not_memLp Z_mble.aestronglyMeasurable hZ
  suffices ∀ (bs : ℕ → ℝ) (_ : Monotone bs) (_ : Tendsto bs atTop atTop),
      Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (Set.indicator {ω | |Z ω| ≤ bs n} |Z| ω)^2 ∂P)
        atTop (𝓝 ∞) by
    have key := this Nat.cast (fun _ _ h ↦ Nat.cast_le.mpr h) tendsto_natCast_atTop_atTop
    have integrand_mono : Monotone fun b ↦
        (∫⁻ ω, ENNReal.ofReal (Set.indicator {ω | |Z ω| ≤ b} |Z| ω)^2 ∂P) := by
      intro b₁ b₂ hb
      apply lintegral_mono
      intro ω
      by_cases hZω : |Z ω| ≤ b₁
      · simp [hZω, hZω.trans hb]
      · simp [hZω]
    rw [ENNReal.tendsto_nhds_top_iff_nnreal] at *
    intro x
    obtain ⟨n, hn⟩ := (key x).exists
    rw [eventually_atTop]
    exact ⟨Nat.cast n, fun b hb ↦ lt_of_lt_of_le hn (integrand_mono hb)⟩
  intro bs bs_mono hbs
  rw [← normsq_Z_infty]
  have Zbabs_mble (b) : Measurable (fun x ↦ ({ω | |Z ω| ≤ b}.indicator |Z| x)) := by
    apply Measurable.indicator (Measurable.norm Z_mble)
    refine measurableSet_le (Measurable.norm Z_mble) measurable_const
  have Zb_sq_mble (b) : Measurable (fun x ↦ ENNReal.ofReal ({ω | |Z ω| ≤ b}.indicator |Z| x) ^ 2) := by
    have aux : Measurable (fun (y : ℝ≥0∞) ↦ (⟨y, 2⟩ : ℝ≥0∞ × ℕ)) := by measurability
    apply (measurable_pow.comp aux).comp
    simp only [ENNReal.some_eq_coe, measurable_coe_nnreal_ennreal_iff]
    refine Measurable.real_toNNReal (Zbabs_mble b)
  apply lintegral_tendsto_of_tendsto_of_monotone
  · exact fun n ↦ (Zb_sq_mble (bs n)).aemeasurable
  · apply Eventually.of_forall
    intro ω n m hnm
    by_cases hZω : |Z ω| ≤ bs n
    · simp [hZω, hZω.trans (bs_mono hnm)]
    · simp [hZω]
  · apply Eventually.of_forall
    intro ω
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hbs (Ici_mem_atTop (|Z ω|))] with n hn using by aesop

lemma ProbabilityTheory.IndepFun.memLp_of_memLp_add {Z W : Ω → ℝ}
    (Z_mble : Measurable Z) (W_mble : Measurable W)
    (ZW_indep : IndepFun Z W P) (add_mem_L2 : MemLp (Z + W) 2 P ) :
    MemLp Z 2 P := by
  -- WellDefined: proof broken by the Mathlib bump (v4.35.0-rc2), sorried.
  sorry

lemma ProbabilityTheory.IndepFun.memLp_two_add_iff' {Z W : Ω → ℝ}
    (Z_mble : Measurable Z) (W_mble : Measurable W) (ZW_indep : IndepFun Z W P) :
    MemLp (Z + W) 2 P ↔ MemLp Z 2 P ∧ MemLp W 2 P := by
  constructor
  · intro hZW
    constructor
    · exact ZW_indep.memLp_of_memLp_add Z_mble W_mble hZW
    · apply ZW_indep.symm.memLp_of_memLp_add W_mble Z_mble
      simpa only [add_comm] using hZW
  · intro ⟨hZ, hW⟩
    exact MemLp.add hZ hW

lemma ProbabilityTheory.IndepFun.memLp_two_add_iff {Z W : Ω → ℝ}
    (Z_mble : AEStronglyMeasurable Z P) (W_mble : AEStronglyMeasurable W P)
    (ZW_indep : IndepFun Z W P) :
    MemLp (Z + W) 2 P ↔ MemLp Z 2 P ∧ MemLp W 2 P := by
  obtain ⟨Z', Z'_mble, _, hZ'⟩ :=
    Z_mble.aemeasurable.exists_ae_eq_range_subset (by simp) Set.univ_nonempty
  obtain ⟨W', W'_mble, _, hW'⟩ :=
    W_mble.aemeasurable.exists_ae_eq_range_subset (by simp) Set.univ_nonempty
  have add_ae_eq : Z + W =ᵐ[P] Z' + W' := EventuallyEq.add hZ' hW'
  rw [memLp_congr_ae hZ', memLp_congr_ae hW', memLp_congr_ae add_ae_eq]
  apply memLp_two_add_iff' Z'_mble W'_mble (ZW_indep.congr hZ' hW')

lemma ProbabilityTheory.IndepFun.evariance_add {Z W : Ω → ℝ}
    (Z_mble : AEStronglyMeasurable Z P) (W_mble : AEStronglyMeasurable W P) (h : IndepFun Z W P) :
    eVar[Z + W; P] = eVar[Z; P] + eVar[W; P] := by
  -- WellDefined: proof broken by the Mathlib bump (v4.35.0-rc2), sorried.
  sorry

omit [IsProbabilityMeasure P] in
lemma indepFun_sum_term' {ι : Type*} {I : Finset ι} {Z : ι → Ω → ℝ}
     (Z_mble : ∀ i, Measurable (Z i)) (Z_indep : iIndepFun Z P) {j : ι} (hj : j ∉ I) :
     IndepFun (∑ i ∈ I, Z i) (Z j) P := by
  -- WellDefined: proof broken by the Mathlib bump (v4.35.0-rc2), sorried.
  sorry

omit [IsProbabilityMeasure P] in
lemma indepFun_sum_term {ι : Type*} {I : Finset ι} {Z : ι → Ω → ℝ}
     (Z_mble : ∀ i, AEStronglyMeasurable (Z i) P) (Z_indep : iIndepFun Z P) {j : ι} (hj : j ∉ I) :
     IndepFun (∑ i ∈ I, Z i) (Z j) P := by
  -- WellDefined: proof broken by the Mathlib bump (v4.35.0-rc2), sorried.
  sorry

lemma ProbabilityTheory.evariance_sum {ι : Type*} [DecidableEq ι]
    {I : Finset ι} {Z : ι → Ω → ℝ} (Z_mble : ∀ i, AEStronglyMeasurable (Z i) P)
    (Z_indep : iIndepFun Z P) :
    eVar[∑ i ∈ I, Z i; P] = ∑ i ∈ I, eVar[Z i; P] := by
  induction' I using Finset.induction_on with a I ha ih
  · simp
  · simp_rw [Finset.sum_insert ha]
    rw [IndepFun.evariance_add, ih]
    · exact Z_mble a
    · exact Finset.aestronglyMeasurable_sum I fun i a ↦ Z_mble i
    · exact (indepFun_sum_term Z_mble Z_indep ha).symm

variable {X : ℕ → Ω → ℝ} (X_mble : ∀ n, Measurable (X n)) (X_indep : iIndepFun X P)
variable {b : ℝ} (X_ae_le_b : ∀ n, |X n| ≤ᵐ[P] (fun _ ↦ b))
variable (X_zeromean : ∀ n, ∫ ω, X n ω ∂P = 0)

lemma eLpNorm_two_sq_sum_terms_eq_sum_evariance (n : ℕ) (X_intble : ∀ n, Integrable (X n) P)
    (X_zeromean : ∀ n, ∫ ω, X n ω ∂P = 0) (X_indep : iIndepFun X P) :
    (eLpNorm (∑ i ∈ Finset.range n, X i) 2 P)^2
      = ∑ i ∈ Finset.range n, eVar[X i; P] := by
  rw [← evariance_eq_eLpNorm_two_sq_of_mean_zero]
  · rw [ProbabilityTheory.evariance_sum ?_ X_indep]
    exact fun i ↦ (X_intble i).aestronglyMeasurable
  · simp_rw [Finset.sum_apply]
    -- WellDefined: `integral_finset_sum` renamed (Mathlib v4.36.0).
    rw [integral_finsetSum _ (fun i _ ↦ X_intble i)]
    simp [X_zeromean]
