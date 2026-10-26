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

-- port: ported from `old/benchmark/FormalConjectures/ErdosProblems/945.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 945

*References:*
 - [erdosproblems.com/945](https://www.erdosproblems.com/945)
 - [ErMi52] Erdős, P. and Mirsky, L., The distribution of values of the divisor function {$d(n)$}. Proc. London Math. Soc. (3) (1952), 257--271.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/945.lean` (formal-conjectures) by
`old/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`old/benchmark/README.md` for the source and the markers, and
`old/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter Real

namespace Erdos945

@[well_defined if [n ≠ (0 : ℕ)]
  by all_goals try wd_conds]
abbrev τ  := fun (n : ℕ) => n.divisors.card

/--
Let $F(x)$ be the maximal $k$ such that there exist $n+1, \dots, n+k \le x$
with $τ(n+1), \dots, τ(n+k)$ all distinct, where $τ(m)$ counts the divisors of $m$. -/
-- port: the dumped conditions were `∀ n, τ n` well defined (`n ≠ 0` for every `n`: false), the
-- `Nonempty` of the set (false for `x < 0`) and its `BddAbove` (`k ≤ x`); dropped, so `F` is usable.
-- junk, benign: `τ` is only applied on `Ioc n (n + k)`, never at `0` (the checker does not see the
-- `InjOn` domain), and `F x = sSup ∅ = 0` only for `x < 0`, which every use (`∀ᶠ x in atTop`)
-- ignores (old verdict of `erdos_945` and its variants).
@[well_defined]
noncomputable def F (x : ℝ) : ℕ :=
  sSup {k | ∃ (n : ℕ), n + k ≤ x ∧ (Set.Ioc n (n + k)).InjOn τ}

-- Implementation note: we define a Prop here and below to be able to easily formulate
-- the equivalence between the two variants. Because the theorems require `answer(sorry)` we
-- can't handle this with `type_of%`.
-- junk, benign: all junk is under `∀ᶠ x in atTop`: `log x ^ O x` is junk only for `x ≤ 1` and
-- `F x = sSup ∅ = 0` only for `x < 0`; `τ` is only applied to `Ioc n (n + k)`, never at `0` (old
-- verdict of `erdos_945` and `erdos_945.variants.equivalence`).
@[well_defined]
def Erdos945Prop : Prop := ∃ O : ℝ → ℝ, O =O[atTop] (1 : ℝ → ℝ) ∧ ∀ᶠ x in atTop, F x ≤ log x ^ O x

/--
Is it true that $F(x) \leq (\log x)^{O(1)}$?
-/
@[category research open, AMS 11]
theorem erdos_945 : answer(sorry) ↔ Erdos945Prop := by
  sorry

-- junk, benign: all junk is under `∀ᶠ x in atTop`: `log x ^ O x` is junk only for `x ≤ 1` and
-- `F x = sSup ∅ = 0` only for `x < 0`; `τ` is only applied to `Ioc n (n + k)`, never at `0`.
#well_defined_obligations erdos_945
attribute [well_defined] erdos_945

-- junk, benign: all junk is under `∀ᶠ x in atTop`: `log x ^ C` is junk only for `x ≤ 1`, and
-- `τ a`, `τ b` are junk only at `0`, while `a, b ≥ x` are positive for large `x` (old verdict of
-- `erdos_945.variants.constant` and `erdos_945.variants.equivalence`).
@[well_defined]
def Erdos945Constant : Prop :=
  ∃ C > (0 : ℝ),  ∀ᶠ x : ℝ in atTop,
    ∃ a b : ℕ, a ≠ b ∧
    ↑a ∈ Set.Icc x (x + log x ^ C) ∧
    ↑b ∈ Set.Icc x (x + log x ^ C) ∧
    τ a = τ b

/--
Is there a constant $C > 0$ such that, for all large $x$, every interval $[x, x+(\log x)C]$
contains two integers with the same number of divisors?
-/
@[category research open, AMS 11]
theorem erdos_945.variants.constant : answer(sorry) ↔ Erdos945Constant := by
  sorry

-- junk, benign: all junk is under `∀ᶠ x in atTop`: `log x ^ C` is junk only for `x ≤ 1`, and
-- `τ a`, `τ b` are junk only at `0`, while `a, b ≥ x` are positive for large `x`.
#well_defined_obligations erdos_945.variants.constant
attribute [well_defined] erdos_945.variants.constant

-- TODO(firsching): show equivalence
/--
The two ways of phrasing the conjecture are equivalent.
-/
@[category textbook, AMS 11]
theorem erdos_945.variants.equivalence : Erdos945Prop ↔ Erdos945Constant := by
  sorry

-- junk, benign: as `erdos_945` and `erdos_945.variants.constant`, all junk is under
-- `∀ᶠ x in atTop` (`log x ^ _` for `x ≤ 1`, `F x` for `x < 0`, `τ 0`, which is never reached).
#well_defined_obligations erdos_945.variants.equivalence
attribute [well_defined] erdos_945.variants.equivalence

/--
Erdős and Mirsky [ErMi52] proved that $\frac{(\log x)^{1/2}}{\log\log x}\ll F(x)$.
-/
@[category research solved, AMS 11]
theorem erdos_945.variants.lower_bound :
    (fun (x : ℕ) => (log x).sqrt /(log x).log) =O[atTop] fun (n : ℕ) => (F n : ℝ) := by
  sorry

#well_defined_obligations erdos_945.variants.lower_bound
attribute [well_defined] erdos_945.variants.lower_bound

/--
Erdős and Mirsky [ErMi52] proved that $\log F(x) \ll \frac{(\log x)^{1/2}}$.
-/
@[category research solved, AMS 11]
theorem erdos_945.variants.upper_bound :
    (fun (n : ℕ) => (F n : ℝ).log) =O[atTop] fun (x : ℕ) => (log x).sqrt /(log x).log := by
  sorry

#well_defined_obligations erdos_945.variants.upper_bound
attribute [well_defined] erdos_945.variants.upper_bound

-- TODO(firsching): add observations what follows from Cramér's conjecture and if every sufficient
-- interval contains a squarefree number.

end Erdos945
