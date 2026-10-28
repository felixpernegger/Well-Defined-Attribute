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

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/Dickson.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Dickson's conjecture

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Dickson%27s_conjecture)
- [PrimePages glossary](https://t5k.org/glossary/xpage/DicksonsConjecture.html)
- [OEIS Wiki](https://oeis.org/wiki/Dickson%27s_conjecture)
- [MathWorld](https://mathworld.wolfram.com/DicksonsConjecture.html)
- [Leonard Eugene Dickson, *History of the Theory of Numbers, Vol. I: Divisibility and Primality*](https://archive.org/details/historyoftheoryo01dickuoft)
- [Arxiv](https://arxiv.org/pdf/0906.3850)
-/

/-! Mirrored from `FormalConjectures/Wikipedia/Dickson.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

open Polynomial
namespace Dickson

/--
**Dickson's conjecture**
If a finite set of linear integer forms $f_i(n) = a_i n+b_i$ satisfies Schinzel condition,
there exist infinitely many natural numbers $m$ such that $f_i(m)$ are primes for all $i$.
-/
@[category research open, AMS 11]
theorem dickson_conjecture (fs : Finset ℤ[X]) (hfs : ∀ f ∈ fs, f.degree = 1 ∧ BunyakovskyCondition f)
    (hfs' : SchinzelCondition fs) : Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime} := by
  sorry

#well_defined_obligations dickson_conjecture
attribute [well_defined] dickson_conjecture

/-  ## Special cases -/

/--
**The generalized twin-prime conjecture**
For any positive integer $k$ there are infinitely many primes $p$ such that $p + 2k$ is prime.
-/
@[category research open, AMS 11]
theorem generalized_twin_primes (k : ℕ) (hk : 0 < k) :
    Infinite {p : ℕ | p.Prime ∧ (p + 2 * k).Prime} := by
  sorry

#well_defined_obligations generalized_twin_primes
attribute [well_defined] generalized_twin_primes

/--
**The infinitude of Sophie Germain primes**
There are infinitely many primes $p$ such that $2p + 1$ is prime.
-/
@[category research open, AMS 11]
theorem infinite_safe_primes :
    Infinite {p : ℕ | Prime p ∧ Prime (2 * p + 1)} := by
  sorry

#well_defined_obligations infinite_safe_primes
attribute [well_defined] infinite_safe_primes

/--
**The infinitude of cousin primes**
There are infinitely many primes $p$ such that $p + 4$ is prime.
-/
@[category research open, AMS 11]
theorem infinite_cousin_primes :
    Infinite {p : ℕ | Prime p ∧ Prime (p + 4)} := by
  sorry

#well_defined_obligations infinite_cousin_primes
attribute [well_defined] infinite_cousin_primes

/--
**The infinitude of sexy primes**
There are infinitely many primes $p$ such that $p + 6$ is prime.
-/
@[category research open, AMS 11]
theorem infinite_sexy_primes :
    Infinite {p : ℕ | Prime p ∧ Prime (p + 6)} := by
  sorry

#well_defined_obligations infinite_sexy_primes
attribute [well_defined] infinite_sexy_primes

/-
## Other consequences
- Landau's fourth problem (primes and perfect squares)
- Twin prime conjecture
- Artin's primitive root conjecture
- First Hardy–Littlewood conjecture

*Reference:* [Arxiv](https://arxiv.org/pdf/0906.3850)
-/

end Dickson
