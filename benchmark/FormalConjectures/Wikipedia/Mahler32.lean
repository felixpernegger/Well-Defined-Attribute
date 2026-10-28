/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjecturesUtil
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/Mahler32.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Mahler's 3/2 Problem

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Mahler%27s_3/2_problem)
-/

/-! Mirrored from `FormalConjectures/Wikipedia/Mahler32.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

namespace Mahler32

/-- For a real number `α`, define `Ω(α)` as
$$
\Omega (\alpha )=\inf _{\theta > 0}\left({\limsup _{n\rightarrow \infty }\left\lbrace
{\theta \alpha ^{n}}\right\rbrace -\liminf _{n\rightarrow \infty }\left\lbrace {\theta \alpha ^{n}}\right\rbrace }\right).
$$
-/
@[well_defined if [∀ (x θ : ℝ), (0 : ℝ) < θ → Filter.IsBoundedUnder (fun (x1 x2 : ℝ) ↦ x1 ≤ x2) Filter.atTop fun (n : ℕ) ↦ Int.fract (θ * α ^ n),
    ∀ (x θ : ℝ), (0 : ℝ) < θ → Filter.IsCoboundedUnder (fun (x1 x2 : ℝ) ↦ x1 ≤ x2) Filter.atTop fun (n : ℕ) ↦ Int.fract (θ * α ^ n),
    ∀ (x θ : ℝ), (0 : ℝ) < θ → Filter.IsBoundedUnder (fun (x1 x2 : ℝ) ↦ x1 ≥ x2) Filter.atTop fun (n : ℕ) ↦ Int.fract (θ * α ^ n),
    ∀ (x θ : ℝ), (0 : ℝ) < θ → Filter.IsCoboundedUnder (fun (x1 x2 : ℝ) ↦ x1 ≥ x2) Filter.atTop fun (n : ℕ) ↦ Int.fract (θ * α ^ n),
    Set.Nonempty (α := ℝ) {x : ℝ | ∃ (θ : ℝ) (_ : (0 : ℝ) < θ), HSub.hSub (α := ℝ) (Filter.limsup (fun (n : ℕ) ↦ Int.fract (θ * α ^ n)) Filter.atTop) (Filter.liminf (fun (n : ℕ) ↦ Int.fract (θ * α ^ n)) Filter.atTop) = x},
    BddBelow (α := ℝ) {x : ℝ | ∃ (θ : ℝ) (_ : (0 : ℝ) < θ), HSub.hSub (α := ℝ) (Filter.limsup (fun (n : ℕ) ↦ Int.fract (θ * α ^ n)) Filter.atTop) (Filter.liminf (fun (n : ℕ) ↦ Int.fract (θ * α ^ n)) Filter.atTop) = x}]
  by all_goals try wd_conds]
noncomputable def Ω (α : ℝ) : ℝ :=
  sInf {Filter.atTop.limsup (fun n ↦ Int.fract (θ * α ^ n))
    - Filter.atTop.liminf (fun n ↦ Int.fract (θ * α ^ n)) | (θ : ℝ) (_ : 0 < θ)}

/-- The **Mahler Conjecture** states that there are no Z-numbers. -/
@[category research open, AMS 11]
theorem mahler_conjecture (x : ℝ) (hx : IsZNumber x) : False := by
  sorry

#well_defined_obligations mahler_conjecture
attribute [well_defined] mahler_conjecture

/-- Mahler's conjecture would follow if `Ω(3/2)` exceeded `1/2`: a Z-number `x` has all
fractional parts `{x (3/2)^n}` below `1/2`, so `Ω(3/2) ≤ 1/2`. -/
@[category textbook, AMS 11]
theorem mahler_conjecture.variants.consequence (H : 1 / 2 < Ω (3 / 2)) :
    type_of% mahler_conjecture := by
  sorry

#well_defined_obligations mahler_conjecture.variants.consequence
attribute [well_defined by
  all_goals first
    | (norm_num at *; done)
    -- sorry: fractional parts lie in `[0, 1)`, so the `limsup`/`liminf` are bounded, and the set of
    -- differences is nonempty (`θ = 1`) and bounded below by `0`.
    | sorry
  ] mahler_conjecture.variants.consequence

/-- Flatto, Lagarias and Pollington proved that for all rational `p/q > 1` in lowest terms with
`q ≥ 2`, we have `Ω(p/q) ≥ 1/p`: for every `θ > 0`, the limit points of `{θ (p/q)^n}` are not
contained in any interval of length less than `1/p`. -/
@[category research solved, AMS 11]
theorem mahler_conjecture.variants.flatto_lagarias_pollington (p q : ℕ) (hq : 1 < q)
    (hpq : p.Coprime q) (hpq' : q < p) : 1 / p ≤ Ω (p / q) := by
  sorry

#well_defined_obligations mahler_conjecture.variants.flatto_lagarias_pollington
attribute [well_defined by
  all_goals try wd_arith
  all_goals first
    | (intros; exact Nat.cast_ne_zero.2 (by omega))
    -- sorry: fractional parts lie in `[0, 1)`, so the `limsup`/`liminf` are bounded, and the set of
    -- differences is nonempty (`θ = 1`) and bounded below by `0`.
    | sorry
  ] mahler_conjecture.variants.flatto_lagarias_pollington

end Mahler32
