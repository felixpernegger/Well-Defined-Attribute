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

-- port: ported from `old/benchmark/FormalConjectures/OEIS/87455.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Expansion of $(1 - x)/(1 - 2 x + 3 x^2)$

This sequence is the expansion of $(1 - x)/(1 - 2 x + 3 x^2)$ in powers of $x$.
It satisfies the linear recurrence relation $a(n) = 2 a(n-1) - 3 a(n-2)$ for $n \ge 2$,
with initial values $a(0)=1$ and $a(1)=1$.

*References:*
- [A087455](https://oeis.org/A087455)-/

/-! Mirrored from `FormalConjectures/OEIS/87455.lean` (formal-conjectures) by
`old/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`old/benchmark/README.md` for the source and the markers, and
`old/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA87455

/-- The primary defining sequence `a`, satisfying $a(n) = 2 a(n-1) - 3 a(n-2)$ for $n \ge 2$,
with initial values $a(0)=1$ and $a(1)=1$. -/
-- ported: recursive, so explicit conditions instead of `for body`, certified below.
def a : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * a (n + 1) - 3 * a n

#well_defined_obligations a
attribute [well_defined] a

/-- The decimal significand of an integer `x`: the unique real number $S(x) \in [1, 10)$ such that
$|x| = S(x) \cdot 10^k$ for some integer $k$, with the convention $S(0) = 0$. -/
@[well_defined if [(1 : ℕ) ≤ (Nat.digits (10 : ℕ) x.natAbs).length,
    (10 : ℝ) ^ ((Nat.digits (10 : ℕ) x.natAbs).length - (1 : ℕ)) ≠ (0 : ℝ)]]
noncomputable def significand (x : ℤ) : ℝ :=
  (x.natAbs : ℝ) / 10 ^ ((Nat.digits 10 x.natAbs).length - 1)

/-- A sequence of integers satisfies Benford's law if, for every $t \in [1, 10)$, the asymptotic
relative frequency of terms whose decimal significand is at most $t$ equals $\log_{10} t$
(Berger-Hill). This is strictly stronger than the law for the leading digit alone. -/
-- junk, benign: the frequencies divide by `N`, junk only at `N = 0`, which `Tendsto … atTop`
-- ignores (reported at `conjecture` in old).
@[well_defined if [∀ t ∈ Set.Ico (1 : ℝ) (10 : ℝ), ∀ (N x : ℕ), x ∈ Finset.range N →
    well_defined% (OeisA87455.significand (s x))]
  by all_goals try wd_conds]
def SatisfiesBenford (s : ℕ → ℤ) : Prop :=
  ∀ t ∈ Set.Ico (1 : ℝ) 10,
    Filter.Tendsto
      (fun N : ℕ =>
        ((Finset.range N).filter (fun n => significand (s n) ≤ t)).card / (N : ℝ))
      Filter.atTop
      (nhds (Real.logb 10 t))

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by rfl

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by rfl

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = -1 := by rfl

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = -5 := by rfl

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = -7 := by rfl

-- port: `a n ≠ 0`, for the obligation of `conjecture` that old left to its junk verdict.
/-- `a (n + 1) ≡ 2 ^ n mod 3`. -/
theorem a_succ_cast : ∀ n, ((a (n + 1) : ℤ) : ZMod 3) = 2 ^ n
  | 0 => by simp [a]
  | n + 1 => by
    rw [show a (n + 1 + 1) = 2 * a (n + 1) - 3 * a n from rfl]
    push_cast
    rw [a_succ_cast n, show (3 : ZMod 3) = 0 from rfl]
    ring

/-- No term of `a` is `0` (`a 0 = 1`, and `a (n + 1) ≡ 2 ^ n mod 3`). -/
theorem a_ne_zero (n : ℕ) : a n ≠ 0 := by
  intro h
  cases n with
  | zero => simp [a] at h
  | succ n =>
    have := a_succ_cast n
    rw [h, Int.cast_zero] at this
    exact pow_ne_zero n (by decide : (2 : ZMod 3) ≠ 0) this.symm

/--
It is an open question whether or not this sequence satisfies Benford's law
[Berger-Hill, 2017; Arno Berger, email, Jan 06 2017]. - N. J. A. Sloane, Feb 08 2017-/
@[category research open, AMS 11 60]
theorem conjecture : answer(sorry) ↔ SatisfiesBenford a := by
  sorry

-- `significand (a n)` needs `a n ≠ 0` (no digits of `0`, `0 - 1` truncates), true as
-- `a n ≡ 2 ^ (n - 1) mod 3` (`a_ne_zero`). The junk at `N = 0` is reported at `SatisfiesBenford`.
#well_defined_obligations conjecture
attribute [well_defined by
  intro t _ N x _
  refine ⟨by norm_num, ?_, by positivity⟩
  exact List.length_pos_of_ne_nil
    (Nat.digits_ne_nil_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (a_ne_zero x)))
  ] conjecture

end OeisA87455
