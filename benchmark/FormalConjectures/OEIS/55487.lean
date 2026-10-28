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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/55487.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Least $m$ such that $\phi(m) = n!$

The smallest positive integer $m$ whose Euler totient equals $n!$.

*References:*
- [A055487](https://oeis.org/A055487)-/

/-! Mirrored from `FormalConjectures/OEIS/55487.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA55487

/-- Least $m$ such that $\phi(m) = n!$. -/
@[well_defined by
  all_goals first
    | exact OrderBot.bddBelow _
    -- sorry: `n!` is a totient: `φ (n! ∏_{p ≤ n} p / (p - 1)) = n!`, where `∏_{p ≤ n} (p - 1)`
    -- divides `(n - 1)!` (distinct factors), so the argument is an integer with prime factors `p ≤ n`.
    | sorry]
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m.totient = n.factorial}

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := IsLeast.csInf_eq <| by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := IsLeast.csInf_eq <| by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 7 := IsLeast.csInf_eq <| by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 35 := IsLeast.csInf_eq <| by decide

/-- Factorial primes: $n$ such that $n! + 1$ is prime (A002981). -/
@[well_defined]
def isFactorialPrime (n : ℕ) : Prop :=
  Nat.Prime (n.factorial + 1)

/-- The least prime $p > \sqrt{n!}$ such that $(p - 1) \mid n!$
    and $q = \frac{n!}{p - 1} + 1$ is prime. -/

@[well_defined if [∀ (p : ℕ), Nat.Prime p → n.factorial.sqrt < p → (1 : ℕ) ≤ p,
    ∀ (p : ℕ), Nat.Prime p → n.factorial.sqrt < p → p - (1 : ℕ) ∣ n.factorial → (1 : ℕ) ≤ p,
    ∀ (p : ℕ), Nat.Prime p → n.factorial.sqrt < p → p - (1 : ℕ) ∣ n.factorial → p - (1 : ℕ) ∣ n.factorial,
    ∀ (p : ℕ), Nat.Prime p → n.factorial.sqrt < p → p - (1 : ℕ) ∣ n.factorial → p - (1 : ℕ) ≠ (0 : ℕ),
    Set.Nonempty (α := ℕ) {p : ℕ | Nat.Prime p ∧ n.factorial.sqrt < p ∧ p - (1 : ℕ) ∣ n.factorial ∧ Nat.Prime (n.factorial / (p - (1 : ℕ)) + (1 : ℕ))},
    BddBelow (α := ℕ) {p : ℕ | Nat.Prime p ∧ n.factorial.sqrt < p ∧ p - (1 : ℕ) ∣ n.factorial ∧ Nat.Prime (n.factorial / (p - (1 : ℕ)) + (1 : ℕ))}]
  by all_goals try wd_conds]
noncomputable def p (n : ℕ) : ℕ :=
  sInf {p : ℕ | Nat.Prime p ∧ Nat.sqrt n.factorial < p ∧ (p - 1) ∣ n.factorial ∧
    Nat.Prime (n.factorial / (p - 1) + 1)}

/-- The complementary prime factor $q = \frac{n!}{p - 1} + 1$. -/
@[well_defined if [well_defined% (OeisA55487.p n),
    (1 : ℕ) ≤ OeisA55487.p n,
    OeisA55487.p n - (1 : ℕ) ∣ n.factorial,
    OeisA55487.p n - (1 : ℕ) ≠ (0 : ℕ)]
  by all_goals try wd_conds]
noncomputable def q (n : ℕ) : ℕ :=
  n.factorial / (p n - 1) + 1

/--
Conjecture: unless $n! + 1$ is prime (i.e., $n \in \text{A002981}$), $a(n) = p q$ where $p$ is the
least prime $> \sqrt{n!}$ such that $(p - 1) \mid n!$ and $q = \frac{n!}{p - 1} + 1$ is prime.
- M. F. Hasler, Oct 04 2009

The conclusion $(p(n)).\text{Prime}$ asserts that such a prime $p$ exists: if no prime satisfies
the search conditions then `p n` is `sInf ∅ = 0`, which is not prime.
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 1 ≤ n) (h_not_prime : ¬ isFactorialPrime n) :
    (p n).Prime ∧ a n = p n * q n := by
  sorry

-- junk, self-refuting: if no prime satisfies the search conditions, `p n` is the junk `sInf ∅ = 0`,
-- which falsifies the conjunct `(p n).Prime` (as the docstring intends). Behind it everything holds.
#well_defined_obligations conjecture
-- port: the helper theorems `p_wellDefinedAt`, `q_wellDefinedAt` (about `p.WellDefinedAt`) are
-- inlined: if `p n` is prime, the set defining it is nonempty (`sInf ∅ = 0`) and `p n` lies in it.
attribute [well_defined by
  all_goals try first
    | exact OrderBot.bddBelow _
    | (intro q hq _ _; have := hq.two_le; omega)
    | exact Nat.nonempty_of_pos_sInf (‹Nat.Prime (p _)›).pos
    | exact ⟨fun _ hp _ => hp.one_lt.le, fun _ hp _ _ => hp.one_lt.le, fun _ _ _ h => h,
        fun _ hp _ _ => by have := hp.two_le; omega,
        Nat.nonempty_of_pos_sInf (‹Nat.Prime (p _)›).pos, OrderBot.bddBelow _⟩
    | exact (‹Nat.Prime (p _)›).one_lt.le
    | exact (Nat.sInf_mem (Nat.nonempty_of_pos_sInf (‹Nat.Prime (p _)›).pos)).2.2.1
    | (have := (‹Nat.Prime (p _)›).two_le; omega)
  ] conjecture

end OeisA55487
