/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/LeCamTheorem.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `LeCamTheorem`

Mirrored from `LiveLeanTriathlonSorry/LeCamTheorem/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

-- ported: recursive, so explicit conditions instead of `for body`, certified below.
noncomputable def independentSum {α : Type} [AddMonoid α] : List (PMF α) → PMF α
  | [] => PMF.pure 0
  | X :: XS => do
    let x ← X
    let y ← independentSum XS
    pure (x + y)

#well_defined_obligations independentSum
attribute [well_defined] independentSum

@[well_defined if [(0 : ℝ) ≤ (↑p : ℝ)]
  by all_goals try wd_conds]
noncomputable def PMF.bernoulliNat_of_unitInterval (p : unitInterval) : PMF ℕ := do
  let x ← PMF.bernoulli p.val.toNNReal (by simp; grind)
  pure (if x = 0 then 0 else 1)

@[AMS 60]
theorem LeCamTheorem (ps : List unitInterval) (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
  let mean := (ps.map (fun p => p.val)).sum
  let sum := independentSum (ps.map (fun k => PMF.bernoulliNat_of_unitInterval (k) ) )
  ∑' k : ℕ,
    |(sum k).toReal - (Real.exp (-mean) * mean ^ k / k.factorial)| ≤ 2 * (ps.map (fun p => p.val ^ 2)).sum := sorry

#well_defined_obligations LeCamTheorem
attribute [well_defined by
  all_goals try wd_arith
  · exact PMF.apply_ne_top _ _
  · -- A PMF and the Poisson weights are summable.
    refine Summable.abs (Summable.sub ?_ ?_)
    · exact ENNReal.summable_toReal (PMF.tsum_coe_ne_top _)
    · simpa [mul_div_assoc] using (Real.summable_pow_div_factorial _).mul_left (Real.exp _)
  ] LeCamTheorem

end Main
