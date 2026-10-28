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

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/PierpontPrime.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Pierpont primes

A Pierpont prime is a prime of the form $2^a 3^b + 1$, where $a$ and $b$ are
nonnegative integers. Marc Gleason conjectured that there are infinitely many.

*References:*
- [Wikipedia, Pierpont prime](https://en.wikipedia.org/wiki/Pierpont_prime)
- [OEIS A005109](https://oeis.org/A005109)
-/

/-! Mirrored from `FormalConjectures/Wikipedia/PierpontPrime.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

namespace PierpontPrime

/-- A Pierpont prime is a prime of the form $2^a3^b + 1$. -/
@[well_defined]
def IsPierpontPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ a b : ℕ, p = 2 ^ a * 3 ^ b + 1

@[category test, AMS 11]
theorem two_isPierpontPrime : IsPierpontPrime 2 := by
  refine ⟨by norm_num, 0, 0, ?_⟩
  norm_num

@[category test, AMS 11]
theorem thirtySeven_isPierpontPrime : IsPierpontPrime 37 := by
  refine ⟨by norm_num, 2, 2, ?_⟩
  norm_num

/-- There are infinitely many Pierpont primes. -/
@[category research open, AMS 11]
theorem infinitely_many_pierpont_primes :
    Set.Infinite {p : ℕ | IsPierpontPrime p} := by
  sorry

#well_defined_obligations infinitely_many_pierpont_primes
attribute [well_defined] infinitely_many_pierpont_primes

end PierpontPrime
