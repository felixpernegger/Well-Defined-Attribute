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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/1223.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Prime gaps

Differences between consecutive primes: $a(n) = p_{n+1} - p_n$.

*References:*
- [A001223](https://oeis.org/A001223)
-/

/-! Mirrored from `FormalConjectures/OEIS/1223.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA1223

/-- Prime gaps: differences between consecutive primes. -/
@[well_defined by
  all_goals try first
    | wd_erdos
    | exact Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.sub_le _ _)]
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else Nat.nth Nat.Prime n - Nat.nth Nat.Prime (n - 1)

-- Every prime gap is well defined: there are infinitely many primes, and `nth` is monotone.

/-- Helper definition for extracting a finite subsequence (pattern) as a list. -/
@[well_defined]
noncomputable def gapSubsequence (startIndex length : ℕ) : List ℕ :=
  (List.range length).map (fun i => a (startIndex + i))

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by rfl

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  change Nat.nth Nat.Prime 1 - Nat.nth Nat.Prime 0 = 1
  rw [Nat.nth_prime_one_eq_three, Nat.nth_prime_zero_eq_two]

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by
  change Nat.nth Nat.Prime 2 - Nat.nth Nat.Prime 1 = 2
  rw [Nat.nth_prime_two_eq_five, Nat.nth_prime_one_eq_three]

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by
  change Nat.nth Nat.Prime 3 - Nat.nth Nat.Prime 2 = 2
  rw [Nat.nth_prime_three_eq_seven, Nat.nth_prime_two_eq_five]

/--
Any subsequence a(n .. n+m) with n > 2 (as to exclude the
untypical primes 2 and 3) should occur infinitely many times at other starting points k.

This is false. The five-term block starting at $n = 3$ is $(2,4,2,4,2)$, and a congruence
modulo $5$ shows that it occurs only at $n = 3$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/epoch-research/LeanOpenProblems-results/blob/f02efd9a8c5fc6a735d2a90c33e24f7278ce0ffc/runs/oeis-full-50usd-oai-jajpvieznaevpoyg/prime_gap_subsequences_occur_infinitely_often/Submission/Spec.lean#L134"]
theorem conjecture :
    ¬ ∀ (n m : ℕ), n ≥ 3 →
      Set.Infinite {k : ℕ | gapSubsequence k (m + 1) = gapSubsequence n (m + 1)} := by
  sorry

#well_defined_obligations conjecture
attribute [well_defined] conjecture

end OeisA1223
