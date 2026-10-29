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
import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/855.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops hypotheses that the obligations or their proofs need (e.g. a
-- condition implying an obligation through a `∀`, or names used by `intro`).
set_option well_defined.pruneContext false


/-!
# Erdős Problem 855

*Reference:* [erdosproblems.com/855](https://www.erdosproblems.com/855)

This is an "eventually" formulation of the Second Hardy–Littlewood conjecture.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/855.lean` (formal-conjectures) by
`scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

-- ported: inlined from `FormalConjectures/Wikipedia/HardyLittlewood.lean`, which the upstream file imports.

open Asymptotics Filter

open scoped Nat.Prime

/-  ## First Hardy-Littlewood Conjecture -/

namespace HardyLittlewood

/--
A prime constellation is a tuple $(p, p + m_1, \dots, p + m_k)$ such that the $m_i$ are
all positive even integers and every entry is a prime number.
-/
@[well_defined if [nat_lit 0 < k.succ,
    m (0 : Fin k.succ) = (0 : ℕ) → ∀ (i : Fin k.succ), nat_lit 0 < k.succ]
  by all_goals try wd_conds]
def IsPrimeConstellation {k : ℕ} (m : Fin k.succ → ℕ) (p : ℕ) : Prop :=
  m 0 = 0 ∧ (∀ i ≠ 0, 0 < m i) ∧ (∀ i, p + 2 * m i |>.Prime)

/--
A prime constellation is said to be admissible if its elements do not form a complete
set of residue classes with respect to any prime.
-/
@[well_defined if [well_defined% (HardyLittlewood.IsPrimeConstellation m p)]
  by all_goals try wd_conds]
def IsAdmissiblePrimeConstellation {k : ℕ} (m : Fin k.succ → ℕ) (p : ℕ) : Prop :=
  IsPrimeConstellation m p ∧ ∀ (q : ℕ), q.Prime → ¬(fun i => (p + 2 * m i : ZMod q)).Surjective

/--
The number of distinct residue classes amongst a tuple $(m_0, \dots, m_k)$ for a prime $q$.
-/
@[well_defined if [Set.Finite (α := ZMod q) (Set.range fun (i : Fin k.succ) ↦ (↑(m i) : ZMod q))]
  by all_goals try wd_conds]
noncomputable def Nat.numResidues (q : ℕ) {k : ℕ} (m : Fin k.succ → ℕ) : ℕ :=
  Set.range (fun i => (m i : ZMod q)) |>.ncard

/--
For a given tuple $(m_1, \dots, m_k)$, this counts number of admissible
prime constellations $(p, p + m_1, \dots, p + m_k)$ where $p \leq n$.
-/
@[well_defined if [∀ (p : ℕ), well_defined% (HardyLittlewood.IsAdmissiblePrimeConstellation m p)]
  by all_goals try wd_conds]
noncomputable def Nat.primeTupleCounting {k : ℕ} (m : Fin k.succ → ℕ) (n : ℕ) : ℕ :=
  open scoped Classical in
  Nat.count (IsAdmissiblePrimeConstellation m) n.succ

/--
The first Hardy–Littlewood conjecture for the tuple $(m_0, m_1, \dots, m_k)$: if $m_0 = 0$ and
the $m_i$ are pairwise distinct, then
$$
  \pi_P(n)\sim C_P\int_2^n\frac{dt}{\log^{k+1}t}.
$$
-/
@[well_defined if [nat_lit 0 < k.succ,
    m (0 : Fin k.succ) = (0 : ℕ) → Function.Injective m → ∀ (q : { q : ℕ // Nat.Prime q ∧ (3 : ℕ) ≤ q }), well_defined% (HardyLittlewood.Nat.numResidues (↑q : ℕ) m),
    m (0 : Fin k.succ) = (0 : ℕ) → Function.Injective m → ∀ (q : { q : ℕ // Nat.Prime q ∧ (3 : ℕ) ≤ q }), (↑(↑q : ℕ) : ℝ) ≠ (0 : ℝ),
    m (0 : Fin k.succ) = (0 : ℕ) → Function.Injective m → ∀ (q : { q : ℕ // Nat.Prime q ∧ (3 : ℕ) ≤ q }), ((1 : ℝ) - (1 : ℝ) / (↑(↑q : ℕ) : ℝ)) ^ k.succ ≠ (0 : ℝ),
    m (0 : Fin k.succ) = (0 : ℕ) → Function.Injective m → Multipliable (α := ℝ) fun (q : { q : ℕ // Nat.Prime q ∧ (3 : ℕ) ≤ q }) ↦ ((1 : ℝ) - HDiv.hDiv (α := ℝ) (↑(HardyLittlewood.Nat.numResidues (↑q : ℕ) m) : ℝ) (↑(↑q : ℕ) : ℝ)) / ((1 : ℝ) - (1 : ℝ) / (↑(↑q : ℕ) : ℝ)) ^ k.succ,
    m (0 : Fin k.succ) = (0 : ℕ) → Function.Injective m → ∀ (n : ℕ), well_defined% (HardyLittlewood.Nat.primeTupleCounting m n),
    m (0 : Fin k.succ) = (0 : ℕ) → Function.Injective m → ∀ (n : ℕ) (q : { q : ℕ // Nat.Prime q ∧ (3 : ℕ) ≤ q }), well_defined% (HardyLittlewood.Nat.numResidues (↑q : ℕ) m),
    m (0 : Fin k.succ) = (0 : ℕ) → Function.Injective m → ∀ (n : ℕ) (q : { q : ℕ // Nat.Prime q ∧ (3 : ℕ) ≤ q }), (↑(↑q : ℕ) : ℝ) ≠ (0 : ℝ),
    m (0 : Fin k.succ) = (0 : ℕ) → Function.Injective m → ∀ (n : ℕ) (q : { q : ℕ // Nat.Prime q ∧ (3 : ℕ) ≤ q }), ((1 : ℝ) - (1 : ℝ) / (↑(↑q : ℕ) : ℝ)) ^ k.succ ≠ (0 : ℝ),
    m (0 : Fin k.succ) = (0 : ℕ) → Function.Injective m → ∀ (n : ℕ), Multipliable (α := ℝ) fun (q : { q : ℕ // Nat.Prime q ∧ (3 : ℕ) ≤ q }) ↦ ((1 : ℝ) - HDiv.hDiv (α := ℝ) (↑(HardyLittlewood.Nat.numResidues (↑q : ℕ) m) : ℝ) (↑(↑q : ℕ) : ℝ)) / ((1 : ℝ) - (1 : ℝ) / (↑(↑q : ℕ) : ℝ)) ^ k.succ,
    m (0 : Fin k.succ) = (0 : ℕ) → Function.Injective m → ∀ (n : ℕ) (t : ℝ), (0 : ℝ) < t,
    m (0 : Fin k.succ) = (0 : ℕ) → Function.Injective m → ∀ (n : ℕ) (t : ℝ), Real.log t ^ k.succ ≠ (0 : ℝ),
    m (0 : Fin k.succ) = (0 : ℕ) → Function.Injective m → ∀ (n : ℕ), CompleteSpace ℝ,
    m (0 : Fin k.succ) = (0 : ℕ) → Function.Injective m → ∀ (n : ℕ), IntervalIntegrable (ε := ℝ) (fun (t : ℝ) ↦ (1 : ℝ) / Real.log t ^ k.succ) MeasureTheory.volume (2 : ℝ) (↑n : ℝ)]
  by
    all_goals try wd_eventually
    wd_pointwise
    all_goals try wd_conds]
def FirstHardyLittlewoodConjectureFor {k : ℕ} (m : Fin k.succ → ℕ) : Prop :=
  m 0 = 0 → Function.Injective m →
    let C : ℝ :=
      2 ^ k * ∏' (q : { q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ
    let π_P : ℕ → ℝ := fun n => (Nat.primeTupleCounting m n : ℝ)
    π_P ~[atTop] fun n => C * ∫ t in (2)..n, 1 / t.log ^ k.succ

/--
Let $P = (m_1, \dots, m_k)$ be a tuple of distinct positive even integers. Let
$\pi_P(n)$ denote the number of primes $p\leq n$ such that $(p, p + m_1, \dots, p + m_k)$
forms an admissible prime constellation. Let $w(q; m_1, \dots, m_k)$ denote the
number of distinct residues of $0, m_1, \dots, m_k$ modulo $q$, and let
$$
  C_P = 2 ^ k\prod_{\substack{q\ \text{prime} \\ q\geq 3}}
    \frac{1 - \frac{w(q; m_1, \dots, m_k)}{q}}{\left(1 - \frac{1}{q}\right)^{k+1}}.
$$
Then
$$
  \pi_P(n)\sim C_P\int_2^n\frac{dt}{\log^{k+1}t}.
$$
-/
@[category research open, AMS 11]
theorem first_hardy_littlewood_conjecture {k : ℕ} (m : Fin k.succ → ℕ) :
    FirstHardyLittlewoodConjectureFor m := by
  sorry

-- Wikipedia URL: https://en.wikipedia.org/wiki/Second_Hardy%E2%80%93Littlewood_conjecture
/-  ## Second Hardy-Littlewood Conjecture -/
@[well_defined]
def SecondHardyLittlewoodConjectureFor (x y : ℕ) : Prop :=
  π (x + y) ≤ π x + π y

/--
For integers $x, y \geq 2$,
$$
  \pi(x + y) \leq \pi(x) + \pi(y),
$$
where $\pi(z)$ denotes the prime-counting function, giving the number of primes up to
and including $z$.
-/
@[category research open, AMS 11]
theorem second_hardy_littlewood_conjecture {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    SecondHardyLittlewoodConjectureFor x y := by
  sorry

/-- Richards [Ri74] showed that only one of the two Hardy-Littlewood conjectures can be true.

[Ri74] Richards, Ian (1974). _On the Incompatibility of Two Conjectures Concerning Primes_. Bull. Amer. Math. Soc. 80: 419–438.
-/
@[category research solved, AMS 11]
theorem not_first_and_secondHardyLittlewoodConjecture :
    (∀ {k : ℕ} (m : Fin k.succ → ℕ), FirstHardyLittlewoodConjectureFor m) →
      ¬(∀ {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y), SecondHardyLittlewoodConjectureFor x y) := by
  sorry

end HardyLittlewood

open Filter
open scoped Nat.Prime

namespace Erdos855

/--
Erdős Problem 855 (Segal's conjecture): $\pi(x + y) \le \pi(x) + \pi(y)$
for all sufficiently large $x, y$, i.e. for all $x, y \ge N$ for some $N$.
-/
@[category research open, AMS 11]
theorem erdos_855 : answer(sorry) ↔
    ∀ᶠ (xy : ℕ × ℕ) in atTop ×ˢ atTop, π (xy.1 + xy.2) ≤ π xy.1 + π xy.2 := by
  sorry

#well_defined_obligations erdos_855
attribute [well_defined] erdos_855

end Erdos855
