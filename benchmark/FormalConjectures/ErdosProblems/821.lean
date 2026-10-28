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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/821.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 821

*References:*
- [erdosproblems.com/821](https://www.erdosproblems.com/821)
- [BaHa98] Baker, R. C. and Harman, G., Shifted primes without large prime factors. Acta Arith.
  (1998), 331--361.
- [Er35b] Erdős, P., On the normal number of prime factors of $p-1$ and some related problems
  concerning Euler's $\varphi$-function. Quart. J. Math. (1935), 205-213.
- [Er74b] Erdős, P., Remarks on some problems in number theory. Math. Balkanica (1974), 197-202.
- [Li22] J. D. Lichtman, Primes in arithmetic progressions to large moduli and shifted primes
  without large prime factors. arXiv:2211.09641 (2022).
- [LuPo11] Luca, Florian and Pollack, Paul, An arithmetic function arising from {C}armichael's
  conjecture. J. Théor. Nombres Bordeaux (2011), 697--714.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/821.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Nat Filter

namespace Erdos821

/--
Let $g(n)$ count the number of $m$ such that $\phi(m)=n$.
-/
@[well_defined if [Set.Finite (α := ℕ) {m : ℕ | φ m = n}]
  by all_goals try wd_conds]
noncomputable def g (n : ℕ) : ℕ :=
  { m : ℕ | totient m = n }.ncard

/--
Is it true that, for every $\epsilon>0$, there exist infinitely many $n$ such that
$g(n) > n^{1-\epsilon}$?
-/
@[category research open, AMS 11]
theorem erdos_821 :
    answer(sorry) ↔ ∀ ε > (0 : ℝ), { n : ℕ | (g n : ℝ) > (n : ℝ) ^ (1 - ε) }.Infinite := by
  sorry

-- junk, benign: `n ^ (1 - ε)` is junk at `n = 0` for `ε > 1` (`0 ^ (1 - ε) = 0`), one value, which
-- does not affect whether the set is infinite. `g n` is well defined: `φ m → ∞`, so the fibre
-- `{m | φ m = n}` is finite.
#well_defined_obligations erdos_821
attribute [well_defined] erdos_821

/--
Pillai proved that $\limsup g(n)=\infty$.
-/
@[category research solved, AMS 11]
theorem erdos_821.variants.pillai :
    atTop.limsup (fun n : ℕ ↦ (g n : EReal)) = ⊤ := by
  sorry

#well_defined_obligations erdos_821.variants.pillai
attribute [well_defined by all_goals try wd_eventually] erdos_821.variants.pillai

/--
Erdős [Er35b] proved that there exists some constant $c>0$ such that $g(n) > n^c$ for infinitely
many $n$.
-/
@[category research solved, AMS 11]
theorem erdos_821.variants.erdos :
    ∃ c > (0 : ℝ), { n : ℕ | (n : ℝ) ^ c < (g n : ℝ) }.Infinite := by
  sorry

#well_defined_obligations erdos_821.variants.erdos
attribute [well_defined by
  all_goals try wd_split
  -- sorry: `φ m ≥ √(m / 2)`, so `φ m → ∞` and each fibre `{m | φ m = n}` is finite.
  all_goals sorry
  ] erdos_821.variants.erdos

/--
The best known bound is that there are infinitely many $n$ such that $g(n) > n^{0.71568\cdots}$,
obtained by Lichtman [Li22] as a consequence of proving that there are
$\geq \frac{x}{(\log x)^{O(1)}}$ many primes $p\leq x$ such that all prime factors of $p-1$ are
$\leq x^{0.2843\cdots}$ (which improves a number of previous exponents, most recently Baker and
Harman [BaHa98]).
-/
@[category research solved, AMS 11]
theorem erdos_821.variants.lichtman :
    ∃ c > (0.71568 : ℝ), { n : ℕ | (n : ℝ) ^ c < (g n : ℝ) }.Infinite := by
  sorry

#well_defined_obligations erdos_821.variants.lichtman
attribute [well_defined by
  all_goals try wd_split
  -- sorry: `φ m ≥ √(m / 2)`, so `φ m → ∞` and each fibre `{m | φ m = n}` is finite.
  all_goals sorry
  ] erdos_821.variants.lichtman

end Erdos821
