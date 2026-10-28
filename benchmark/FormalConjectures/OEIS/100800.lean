/-
Copyright 2026 The Formal Conjectures Authors.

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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/100800.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Conjectures associated with A100800

Let $f(n) = n + \text{sum of the digits of } n$. If $f(n)$ is multiple of $n$ then $a(n)= f(n)$
else $a(n) = f(f(f(n)))\dots$ until one gets a multiple of $n$; $a(n) = 0$ if no such number
exists.

*References:*
- [A100800](https://oeis.org/A100800)
-/

/-! Mirrored from `FormalConjectures/OEIS/100800.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA100800

open Nat Function

/-- The sum of the decimal digits of a natural number. -/
@[well_defined]
def sumDigits (n : ℕ) : ℕ := ((10).digits n).sum

/-- The function $f(n) = n + \text{sum of the digits of } n$. -/
@[well_defined if [well_defined% (OeisA100800.sumDigits n)]
  by all_goals try wd_conds]
def f (n : ℕ) : ℕ := n + sumDigits n

open Classical in
/--
a n is the first iteration of $f(n) = n + \text{sum of the digits of } n$ that is a multiple of $n$.
$a(n) = 0$ if no such number exists.
-/
@[well_defined if [∀ (k i : ℕ), i < k + (1 : ℕ) → (∀ (y : ℕ), Membership.mem (γ := Set ℕ) ∅ y → well_defined% (OeisA100800.f y)) ∧ well_defined% (OeisA100800.f (WellDefined.rawIterate OeisA100800.f i n)),
    (∃ (k : ℕ), (fun (k : ℕ) ↦ n ∣ OeisA100800.f^[k + (1 : ℕ)] n) k) → ∀ (k i : ℕ), i < k + (1 : ℕ) → (∀ (y : ℕ), Membership.mem (γ := Set ℕ) ∅ y → well_defined% (OeisA100800.f y)) → ∀ (y : ℕ), Membership.mem (γ := Set ℕ) ∅ y → well_defined% (OeisA100800.f y),
    (∃ (k : ℕ), (fun (k : ℕ) ↦ n ∣ OeisA100800.f^[k + (1 : ℕ)] n) k) → ∀ (k i : ℕ), i < k + (1 : ℕ) → (∀ (y : ℕ), Membership.mem (γ := Set ℕ) ∅ y → well_defined% (OeisA100800.f y)) ∧ well_defined% (OeisA100800.f (WellDefined.rawIterate OeisA100800.f i n)),
    (∃ (k : ℕ), (fun (k : ℕ) ↦ n ∣ OeisA100800.f^[k + (1 : ℕ)] n) k) → ∀ (i k i : ℕ), i < k + (1 : ℕ) → (∀ (y : ℕ), Membership.mem (γ := Set ℕ) ∅ y → well_defined% (OeisA100800.f y)) → ∀ (y : ℕ), Membership.mem (γ := Set ℕ) ∅ y → well_defined% (OeisA100800.f y),
    (∃ (k : ℕ), (fun (k : ℕ) ↦ n ∣ OeisA100800.f^[k + (1 : ℕ)] n) k) → ∀ (i k i : ℕ), i < k + (1 : ℕ) → (∀ (y : ℕ), Membership.mem (γ := Set ℕ) ∅ y → well_defined% (OeisA100800.f y)) ∧ well_defined% (OeisA100800.f (WellDefined.rawIterate OeisA100800.f i n)),
    ∀ (h : ∃ (k : ℕ), (fun (k : ℕ) ↦ n ∣ OeisA100800.f^[k + (1 : ℕ)] n) k), ∀ i < Nat.find (p := fun (k : ℕ) ↦ n ∣ OeisA100800.f^[k + (1 : ℕ)] n) h + (1 : ℕ), (∀ (y : ℕ), Membership.mem (γ := Set ℕ) ∅ y → well_defined% (OeisA100800.f y)) → ∀ (y : ℕ), Membership.mem (γ := Set ℕ) ∅ y → well_defined% (OeisA100800.f y),
    ∀ (h : ∃ (k : ℕ), (fun (k : ℕ) ↦ n ∣ OeisA100800.f^[k + (1 : ℕ)] n) k), ∀ i < Nat.find (p := fun (k : ℕ) ↦ n ∣ OeisA100800.f^[k + (1 : ℕ)] n) h + (1 : ℕ), (∀ (y : ℕ), Membership.mem (γ := Set ℕ) ∅ y → well_defined% (OeisA100800.f y)) ∧ well_defined% (OeisA100800.f (WellDefined.rawIterate OeisA100800.f i n))]
  by all_goals try wd_conds]
noncomputable def a (n : ℕ) : ℕ :=
  -- P(k) holds if the (k+1)-th iteration of f is a multiple of n.
  -- k=0 corresponds to the first iteration, f(n).
  let P (k : ℕ) : Prop := n ∣ Nat.iterate f (k + 1) n

  -- We use the noncomputable definition of finding the minimum index if it exists,
  -- or returning 0 otherwise, using the standard classical definition pattern.
  dite (∃ k, P k)
    (fun h_exists =>
      let k₀ : ℕ := Nat.find h_exists
      Nat.iterate f (k₀ + 1) n)
    (fun _ => 0)

/-- If `n` already divides `f n`, the search stops immediately and `a n = f n`.  -/
@[category API, AMS 11]
lemma a_of_dvd {n : ℕ} (h : n ∣ f n) : a n = f n := by
  have hex : ∃ k, n ∣ f^[k + 1] n := ⟨0, by simpa using h⟩
  have hfind : Nat.find hex = 0 := (Nat.find_eq_zero hex).2 (by simpa using h)
  rw [a, dite_eq_left hex, hfind]
  simp

/-- Term theorems verifying the first few values of the sequence against the official OEIS b-file -/
@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by rw [a_of_dvd (by norm_num)]; norm_num [f, sumDigits]

@[category test, AMS 11]
theorem a_2 : a 2 = 4 := by rw [a_of_dvd (by norm_num [f, sumDigits])]; norm_num [f, sumDigits]

@[category test, AMS 11]
theorem a_3 : a 3 = 6 := by rw [a_of_dvd (by norm_num [f, sumDigits])]; norm_num [f, sumDigits]

@[category test, AMS 11]
theorem a_4 : a 4 = 8 := by rw [a_of_dvd (by norm_num [f, sumDigits])]; norm_num [f, sumDigits]

@[category test, AMS 11]
theorem a_5 : a 5 = 10 := by rw [a_of_dvd (by norm_num [f, sumDigits])]; norm_num [f, sumDigits]

/-- A100800 Conjecture: No term is zero. -/
@[category research open, AMS 11]
theorem conjecture : ∀ (n : ℕ), n ≠ 0 → a n ≠ 0 := by
  sorry

#well_defined_obligations conjecture
attribute [well_defined] conjecture

end OeisA100800
