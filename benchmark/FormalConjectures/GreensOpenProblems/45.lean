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

-- port: ported from `Archive/benchmark/FormalConjectures/GreensOpenProblems/45.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Ben Green's Open Problem 45

Can we pick residue classes $a_p \pmod{p}$, one for each prime $p \leq N$,
such that every integer $\leq N$ lies in at least 10 of them?

*References:*
- [Ben Green's Open Problem 45](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.45)
- [erdosproblems.com/689](https://www.erdosproblems.com/689)

The version of this problem with $10$ replaced by $2$ is `Erdos689.erdos_689` in
`FormalConjectures.ErdosProblems.«689»`.
-/

/-! Mirrored from `FormalConjectures/GreensOpenProblems/45.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/GreensOpenProblems/RESULTS.md` for the triage. -/

-- ported: inlined from `FormalConjectures/ErdosProblems/689.lean`, which the upstream file imports.

namespace Erdos689

/--
Let `n` be sufficiently large. Is there some choice of congruence class `a_p` for all primes
`2 ≤ p ≤ n` such that every integer in `[1,n]` satisfies at least two of the congruences
`≡ a_p (mod p)`?
-/
@[category research open, AMS 11]
theorem erdos_689 :
    answer(sorry) ↔ ∀ᶠ n in .atTop, ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 n,
      2 ≤ (Finset.Icc 1 n |>.filter fun p => p.Prime ∧ a p ≡ m [MOD p]).card := by
  sorry

end Erdos689

namespace Green45

/--
Can we pick residue classes $a_p \pmod{p}$, one for each prime $p \leq N$, such that every
integer $\leq N$ lies in at least $10$ of them?

Erdős remarks that he does not know how to answer it with $10$ replaced by $2$;
this is `Erdos689.erdos_689`.
-/
@[category research open, AMS 11]
theorem green_45 :
    answer(sorry) ↔ ∀ᶠ N in .atTop, ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 N,
      10 ≤ (Finset.Icc 1 N |>.filter fun p => p.Prime ∧ a p ≡ m [MOD p]).card := by
  sorry

#well_defined_obligations green_45
attribute [well_defined] green_45

end Green45
