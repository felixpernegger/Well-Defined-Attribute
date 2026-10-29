/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/HardyLittlewoodTauberian.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `HardyLittlewoodTauberian`

Mirrored from `LiveLeanTriathlonSorry/HardyLittlewoodTauberian/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Filter Topology Asymptotics Real

@[AMS 26]
theorem tauberian {a : ℕ → ℝ} (ha : 0 ≤ a)
    (h : (fun (y : ℝ) ↦ ∑' k : ℕ, a k * rexp (-k * y)) ~[𝓝[>] 0] (fun (y : ℝ) ↦ 1 / y)) :
    (fun n ↦ ∑ k ∈ Finset.range n, a k) ~[atTop] (fun n ↦ ↑n) := sorry

-- refactored: see `tauberian.refactored` (certified) and `tauberian.iff_refactored`.
-- self-guarding: `∑' k, a k * exp (-k * y)` is only summable for small `y > 0` if `h` holds: as
-- `a ≥ 0`, divergence at `y₀` means divergence on `(0, y₀]`, where the junk `tsum = 0` contradicts
-- `~ 1 / y`. `y ≠ 0` holds eventually in `𝓝[>] 0`, the only place `h` looks.
#well_defined_obligations tauberian
attribute [well_defined by all_goals try wd_eventually] tauberian


/-- `tauberian` without junk values: the generating function lives on `y > 0` (a function on
`Set.Ioi 0`, compared along `𝓝[>] 0` pulled back), and its summability there is a hypothesis.
Equivalent to `tauberian` (`tauberian.iff_refactored`). -/
theorem tauberian.refactored {a : ℕ → ℝ} (ha : 0 ≤ a)
    (hs : ∀ y : Set.Ioi (0 : ℝ), Summable fun k : ℕ ↦ a k * rexp (-k * y))
    (h : (fun (y : Set.Ioi (0 : ℝ)) ↦ ∑' k : ℕ, a k * rexp (-k * y))
      ~[comap Subtype.val (𝓝[>] 0)] (fun y ↦ 1 / (y : ℝ))) :
    (fun n ↦ ∑ k ∈ Finset.range n, a k) ~[atTop] (fun n ↦ ↑n) := sorry

#well_defined_obligations tauberian.refactored
attribute [well_defined by
  all_goals try wd_eventually
  wd_pointwise
  -- `x` is the variable of `∀ᶠ`.
  all_goals exact hs x
  ] tauberian.refactored

theorem tauberian.iff_refactored : type_of% @tauberian ↔ type_of% @tauberian.refactored := by
  -- `~[𝓝[>] 0]` of functions on `ℝ` is `~[comap val (𝓝[>] 0)]` of their restrictions to `Ioi 0`,
  -- as `Ioi 0 ∈ 𝓝[>] 0`.
  have key : ∀ F g : ℝ → ℝ, (F ~[𝓝[>] 0] g) ↔
      ((fun y : Set.Ioi (0 : ℝ) ↦ F y) ~[comap Subtype.val (𝓝[>] 0)] (fun y ↦ g y)) := by
    intro F g
    have hm : map Subtype.val (comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (𝓝[>] 0)) = 𝓝[>] 0 :=
      map_comap_of_mem (by rw [Subtype.range_coe]; exact self_mem_nhdsWithin)
    unfold IsEquivalent
    rw [← hm, isLittleO_map, hm]
    rfl
  constructor
  · intro H a ha hs h
    exact H ha ((key (fun y ↦ ∑' k : ℕ, a k * rexp (-k * y)) (fun y ↦ 1 / y)).2 h)
  · intro H a ha h
    refine H ha ?_ ((key (fun y ↦ ∑' k : ℕ, a k * rexp (-k * y)) (fun y ↦ 1 / y)).1 h)
    -- Summability for `y > 0` follows from `h`: for `a ≥ 0`, divergence at some `y₀ > 0` gives
    -- divergence on `(0, y₀]` (the terms only grow as `y` decreases), so the `tsum` is `0` there,
    -- and `0 ~ 1 / y` near `0⁺` is false.
    rintro ⟨y₀, hy₀⟩
    by_contra hns
    have hsmall : ∀ y ∈ Set.Ioc (0 : ℝ) y₀, ¬ Summable fun k : ℕ ↦ a k * rexp (-k * y) := by
      intro y hy hsum
      refine hns (Summable.of_nonneg_of_le (fun k => mul_nonneg (ha k) (exp_pos _).le)
        (fun k => mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (ha k)) hsum)
      nlinarith [hy.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hev : (fun y : ℝ ↦ ∑' k : ℕ, a k * rexp (-k * y)) =ᶠ[𝓝[>] 0] 0 := by
      filter_upwards [Ioc_mem_nhdsGT (Set.mem_Ioi.1 hy₀)] with y hy
      exact tsum_eq_zero_of_not_summable (hsmall y hy)
    have h0 := isEquivalent_zero_iff_eventually_zero.1 (h.congr_left hev).symm
    obtain ⟨y, hy1, hy2⟩ := (h0.and self_mem_nhdsWithin).exists
    exact one_div_ne_zero (Set.mem_Ioi.1 hy2).ne' hy1

end Main
