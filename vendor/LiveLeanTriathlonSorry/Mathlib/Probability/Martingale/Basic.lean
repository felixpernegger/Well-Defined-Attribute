/-
Copyright (c) 2025 Kalle Kytölä. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kalle Kytölä and Numina team
-/
module

public import LiveLeanTriathlonSorry.Mathlib.Probability.Process.FiltrationNaturalLT
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.Attr.Register

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma sum_terms_mgale' {X : ℕ → Ω → ℝ} (X_mble : ∀ n, Measurable (X n))
    (X_intble : ∀ n, Integrable (X n) P) (X_zeromean : ∀ n, ∫ ω, X n ω ∂P = 0)
    (X_indep : iIndepFun X P) :
    Martingale (m0 := ‹MeasurableSpace Ω›) (fun n ↦ ∑ (i : Fin n), X i)
               (Filtration.naturalLT (m := ‹MeasurableSpace Ω›) X (by measurability)) P := by
  -- WellDefined: proof broken by the Mathlib bump (v4.35.0-rc2), sorried.
  sorry

lemma sum_terms_mgale {X : ℕ → Ω → ℝ} (X_mble : ∀ n, Measurable (X n))
    (X_intble : ∀ n, Integrable (X n) P) (X_zeromean : ∀ n, ∫ ω, X n ω ∂P = 0)
    (X_indep : iIndepFun X P) :
    Martingale (m0 := ‹MeasurableSpace Ω›) (fun n ↦ ∑ i ∈ Finset.range n, X i)
               (Filtration.naturalLT X (by measurability) ) P := by
  convert sum_terms_mgale' X_mble X_intble X_zeromean X_indep
  exact Finset.sum_range X
