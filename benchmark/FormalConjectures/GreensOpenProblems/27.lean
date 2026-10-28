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

-- port: ported from `Archive/benchmark/FormalConjectures/GreensOpenProblems/27.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Green's Open Problem 27

References:
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.27)
- [Be23] Bedert, Benjamin. "On unique sums in Abelian groups." Combinatorica 44.2 (2024): 269-298.
- [St76] Straus, E. G. "Differences of residues (mod p)." Journal of Number Theory 8.1 (1976): 40-42.
-/

/-! Mirrored from `FormalConjectures/GreensOpenProblems/27.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/GreensOpenProblems/RESULTS.md` for the triage. -/

open Asymptotics Filter

namespace Green27

/--
This is $m(p)$ in [Be23]: the size of the smallest set $A \subset \mathbb{Z} / p\mathbb{Z}$ (with
at least two elements) for which no element in the sumset $A + A$ has a unique representation.
-/
@[well_defined if [Set.Nonempty (α := ℝ) {x : ℝ | ∃ (A : Finset (ZMod p)) (_ : (2 : ℕ) ≤ A.card) (_ : HasNoUniqueRepresentation A), (↑A.card : ℝ) = x},
    BddBelow (α := ℝ) {x : ℝ | ∃ (A : Finset (ZMod p)) (_ : (2 : ℕ) ≤ A.card) (_ : HasNoUniqueRepresentation A), (↑A.card : ℝ) = x}]
  by all_goals try wd_conds]
noncomputable def m (p : ℕ) : ℝ :=
  (sInf { (A.card) | (A : Finset (ZMod p)) (_ : 2 ≤ A.card) (_ : HasNoUniqueRepresentation A) } : ℝ)

/-- `atTop` restricted to prime numbers. -/
@[well_defined]
def primesAtTop : Filter ℕ := atTop ⊓ 𝓟 {p : ℕ | p.Prime}

/-- Best-known lower bound [Be23, Theorem 3]. -/
@[well_defined if [(0 : ℝ) < (↑p : ℝ),
    (0 : ℝ) < Real.log (↑p : ℝ),
    (0 : ℝ) < Real.log (Real.log (↑p : ℝ)),
    (0 : ℝ) ≤ Real.log (Real.log (Real.log (↑p : ℝ))),
    (0 : ℝ) < Real.log (Real.log (Real.log (↑p : ℝ))),
    Real.log (Real.log (Real.log (Real.log (↑p : ℝ)))) ≠ (0 : ℝ)]
  by all_goals try wd_conds]
noncomputable def lowerBest (p : ℕ) : ℝ :=
  (Real.sqrt (Real.log (Real.log (Real.log (p : ℝ)))) /
   Real.log (Real.log (Real.log (Real.log (p : ℝ))))) * Real.log (p : ℝ)

/-- Best-known upper bound [Be23, Theorem 5]. -/
@[well_defined if [(0 : ℝ) < (↑p : ℝ)]
  by all_goals try wd_conds]
noncomputable def upperBest (p : ℕ) : ℝ := (Real.log (p : ℝ)) ^ 2

/--
What is the size of the smallest set $A \subset \mathbb{Z} / p\mathbb{Z}$ (with at least two elements)
for which no element in the sumset $A + A$ has a unique representation?
-/
@[category research open, AMS 5 11]
theorem green_27.equivalent :
  (answer(sorry) : ℕ → ℝ) ~[primesAtTop] m := by
  sorry

-- junk, benign: `m p` is `sInf ∅ = 0` where no admissible `A` exists: `p = 0` (`ZMod 0 = ℤ`, the
-- sum of the two largest elements is unique), `p = 1`, and the prime `p = 2` (`{0, 1}` has the
-- unique sum `1`); `primesAtTop` ignores non-primes and finitely many primes.
#well_defined_obligations green_27.equivalent
attribute [well_defined by all_goals try wd_eventually] green_27.equivalent

/-- Propose a better lower bound along primes. -/
@[category research open, AMS 5 11]
theorem green_27.lower :
    let ans := (answer(sorry) : ℕ → ℝ)
    (lowerBest =o[primesAtTop] ans) ∧ (ans =O[primesAtTop] m) := by
  sorry

-- junk, benign: `m p` is `sInf ∅ = 0` where no admissible `A` exists: `p = 0` (`ZMod 0 = ℤ`, the
-- sum of the two largest elements is unique), `p = 1`, and the prime `p = 2` (`{0, 1}` has the
-- unique sum `1`); `primesAtTop` ignores non-primes and finitely many primes.
-- `lowerBest p` needs `log (log (log (log p))) ≠ 0` etc., junk at small `p`.
#well_defined_obligations green_27.lower
attribute [well_defined by all_goals try wd_eventually] green_27.lower

/-- Propose a better upper bound along primes. -/
@[category research open, AMS 5 11]
theorem green_27.upper :
    let ans := (answer(sorry) : ℕ → ℝ)
    (ans =o[primesAtTop] upperBest) ∧ (m =O[primesAtTop] ans) := by
  sorry

-- junk, benign: `m p` is `sInf ∅ = 0` where no admissible `A` exists: `p = 0` (`ZMod 0 = ℤ`, the
-- sum of the two largest elements is unique), `p = 1`, and the prime `p = 2` (`{0, 1}` has the
-- unique sum `1`); `primesAtTop` ignores non-primes and finitely many primes.
-- `upperBest p = log p ^ 2` at `p = 0`, not a prime.
#well_defined_obligations green_27.upper
attribute [well_defined by all_goals try wd_eventually] green_27.upper

/--
We have $m(p) \geq \omega(p) \log p$ for some function $\omega(p)$ tending to infinity [Be23, Theorem 3].
-/
@[category research solved, AMS 5 11]
theorem green_27.variants.lower_be23 :
  ∃ ω : ℕ → ℝ, Tendsto ω primesAtTop atTop ∧
    ∀ᶠ p in primesAtTop,
      ω p * Real.log (p : ℝ) ≤ m p := by
  sorry

-- junk, benign: `m p` is `sInf ∅ = 0` where no admissible `A` exists: `p = 0` (`ZMod 0 = ℤ`, the
-- sum of the two largest elements is unique), `p = 1`, and the prime `p = 2` (`{0, 1}` has the
-- unique sum `1`); `primesAtTop` ignores non-primes and finitely many primes.
-- `log p` at `p = 0`, not a prime.
#well_defined_obligations green_27.variants.lower_be23
attribute [well_defined by all_goals try wd_eventually] green_27.variants.lower_be23

/-- Upper bound: $m(p) \ll (\log p)^2$ [Be23, Theorem 5]. -/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at "https://github.com/mkwatson/unique-sums-notes/blob/d4383f93a52e3a916ccce78d5fb7739c3bf3dabc/Green27Upper/Theorem.lean#L26"]
theorem green_27.variants.upper_be23 :
  m =O[primesAtTop] upperBest := by
  sorry

-- junk, benign: `m p` is `sInf ∅ = 0` where no admissible `A` exists: `p = 0` (`ZMod 0 = ℤ`, the
-- sum of the two largest elements is unique), `p = 1`, and the prime `p = 2` (`{0, 1}` has the
-- unique sum `1`); `primesAtTop` ignores non-primes and finitely many primes.
-- `upperBest p = log p ^ 2` at `p = 0`, not a prime.
#well_defined_obligations green_27.variants.upper_be23
attribute [well_defined by all_goals try wd_eventually] green_27.variants.upper_be23

/-- Previous best-known lower bound $\log p \ll m(p)$ from [St76]. -/
@[category research solved, AMS 5 11]
theorem green_27.variants.previous_lower :
  (fun p ↦ Real.log (p : ℝ)) =O[primesAtTop] m := by
  sorry

-- junk, benign: `m p` is `sInf ∅ = 0` where no admissible `A` exists: `p = 0` (`ZMod 0 = ℤ`, the
-- sum of the two largest elements is unique), `p = 1`, and the prime `p = 2` (`{0, 1}` has the
-- unique sum `1`); `primesAtTop` ignores non-primes and finitely many primes.
-- `log p` at `p = 0`, not a prime.
#well_defined_obligations green_27.variants.previous_lower
attribute [well_defined by all_goals try wd_eventually] green_27.variants.previous_lower

/-- Previous best-known upper bound $m(p) \ll \sqrt{p}$ from [Be23]. -/
@[category research solved, AMS 5 11]
theorem green_27.variants.previous_upper :
  m =O[primesAtTop] (fun p ↦ Real.sqrt (p : ℝ)) := by
  sorry

-- junk, benign: `m p` is `sInf ∅ = 0` where no admissible `A` exists: `p = 0` (`ZMod 0 = ℤ`, the
-- sum of the two largest elements is unique), `p = 1`, and the prime `p = 2` (`{0, 1}` has the
-- unique sum `1`); `primesAtTop` ignores non-primes and finitely many primes.
#well_defined_obligations green_27.variants.previous_upper
attribute [well_defined by all_goals try wd_eventually] green_27.variants.previous_upper

end Green27
