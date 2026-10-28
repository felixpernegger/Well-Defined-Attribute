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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/354.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false

/-!

# Erdős Problem 354
*Reference:* [erdosproblems.com/354](https://www.erdosproblems.com/354)

-/

/-! Mirrored from `FormalConjectures/ErdosProblems/354.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos354

/-- The sequence `⌊a⌋, ⌊γ * a⌋, ⌊γ ^ 2 * a⌋, ..., ⌊γ ^ i * a⌋, ...`. -/
@[well_defined]
noncomputable def FloorMultiples (a γ : ℝ) (n : ℕ) : ℤ := ⌊γ ^ n * a⌋

/-- The sequence `⌊a⌋, ⌊b⌋, ⌊γ * a⌋, ⌊γ * b⌋, ... ⌊γ ^ i * a⌋, ⌊γ ^ i * b⌋, ...` -/
@[well_defined if [n % (2 : ℕ) = (0 : ℕ) → (2 : ℕ) ∣ n,
    n % (2 : ℕ) = (0 : ℕ) → (2 : ℕ) ≠ (0 : ℕ),
    ¬n % (2 : ℕ) = (0 : ℕ) → (2 : ℕ) ∣ n,
    ¬n % (2 : ℕ) = (0 : ℕ) → (2 : ℕ) ≠ (0 : ℕ)]
  by all_goals try wd_conds]
noncomputable def FloorMultiples.interleave (a b γ : ℝ) (n : ℕ) : ℤ :=
  if n % 2 = 0 then
    FloorMultiples a γ (n / 2)
  else
    FloorMultiples b γ (n / 2)

/-- Let $\alpha,\beta\in \mathbb{R}_{>0}$ such that $\alpha/\beta$ is irrational. Is the multiset
$$\{ \lfloor \alpha\rfloor,\lfloor 2\alpha\rfloor,\lfloor 4\alpha\rfloor,\ldots\}\cup
\{ \lfloor \beta\rfloor,\lfloor 2\beta\rfloor,\lfloor 4\beta\rfloor,\ldots\}$$ complete? -/
@[category research open, AMS 11]
theorem erdos_354.parts.i : answer(sorry) ↔ ∀ᵉ (α > 0) (β > 0), Irrational (α / β) →
    IsAddCompleteNatSeq' (FloorMultiples.interleave α β 2) := by
  sorry

-- intended truncation: `FloorMultiples.interleave` uses `n / 2` for odd `n` too, meant as the floor
-- (term `(n - 1) / 2` of the second sequence); for even `n` the division is exact (proved).
#well_defined_obligations erdos_354.parts.i
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_leaves
  all_goals try exact Nat.dvd_of_mod_eq_zero ‹_›
  ] erdos_354.parts.i

/-- Let $\alpha,\beta\in \mathbb{R}_{>0}$ such that $\alpha/\beta$ is irrational. Is
$$\{ \lfloor \alpha\rfloor,\lfloor \gamma\alpha\rfloor,\lfloor \gamma^2\alpha\rfloor,\ldots\}\cup
\{ \lfloor \beta\rfloor,\lfloor \gamma\beta\rfloor,\lfloor \gamma^2\beta\rfloor,\ldots\}$$ complete? -/
@[category research open, AMS 11]
theorem erdos_354.parts.ii : answer(sorry) ↔ ∃ γ ∈ Set.Ioo (1 : ℝ) 2, ∀ᵉ (α > 0) (β > 0), Irrational (α / β) →
    IsAddCompleteNatSeq' (FloorMultiples.interleave α β γ) := by
  sorry

-- intended truncation: `FloorMultiples.interleave` uses `n / 2` for odd `n` too, meant as the floor
-- (term `(n - 1) / 2` of the second sequence); for even `n` the division is exact (proved).
#well_defined_obligations erdos_354.parts.ii
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_leaves
  all_goals try exact Nat.dvd_of_mod_eq_zero ‹_›
  ] erdos_354.parts.ii

end Erdos354
