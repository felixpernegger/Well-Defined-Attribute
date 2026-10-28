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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/851.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 851

*References:*
- [erdosproblems.com/851](https://www.erdosproblems.com/851)
- [Pr26] D. Price and GPT-5.2 Pro, [Erdős problem 851](https://www.overleaf.com/read/svgbjzpxxppv#4eea7e) (2026)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/851.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos851

/--
`TwoPowAddSet r` is the set of integers of the form `2^k+n`, where `k ≥ 0` and `n` has at most `r`
prime divisors.
-/
-- junk, benign: `n.primeFactors` at `n = 0` (`∅`, so `0` counts as having at most `r` prime
-- divisors): this only adds the powers of two `2 ^ k + 0`, a set of density zero, which does not
-- change the lower density in `erdos_851` (old: untriaged there, a density statement).
@[well_defined]
def TwoPowAddSet (r : ℕ) := {(2 ^ k + n) | (k : ℕ) (n : ℕ) (_ : n.primeFactors.card ≤ r)}

/-- The set of integers of the form `2^k+p`, where `k ≥ 0` and `p` is prime. -/
@[well_defined]
def twoPowAddPrimeSet : Set ℕ := {(2 ^ k + p) | (k : ℕ) (p : ℕ) (_ : p.Prime)}

/--
The set of integers of the form `2^k+p` (where `p` is prime) has positive lower density.
-/
@[category research solved, AMS 11]
theorem erdos_851.variants.romanoff : 0 < Set.lowerDensity twoPowAddPrimeSet := by
  sorry

#well_defined_obligations erdos_851.variants.romanoff
attribute [well_defined by
  all_goals first | wd_lt_tactics | wd_erdos
  ] erdos_851.variants.romanoff

/--
Let $\epsilon > 0$. Is there some $r \ll_\epsilon 1$ such that the density of integers of the
form $2^k+n$, where $k \geq 0$ and $n$ has at most $r$ prime divisors, is at least $1-\epsilon$?

This was proved affirmatively by Price and GPT-5.2 Pro [Pr26].
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos851.lean#L37"]
theorem erdos_851 (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1) : ∃ r,
    1 - ε ≤ (TwoPowAddSet r).lowerDensity := by
  sorry

#well_defined_obligations erdos_851
attribute [well_defined by
  all_goals first | wd_lt_tactics | wd_erdos
  ] erdos_851

end Erdos851
