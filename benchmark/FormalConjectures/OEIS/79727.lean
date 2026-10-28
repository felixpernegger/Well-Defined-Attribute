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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/79727.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# $a(n) = \sum_{k=0}^n \binom{2k}{k}^3$

The sequence $a(n) = 1 + \binom{2}{1}^3 + \binom{4}{2}^3 + \cdots + \binom{2n}{n}^3$:
$$a(n) = \sum_{k=0}^n \binom{2k}{k}^3$$

*References:*
- [A079727](https://oeis.org/A079727)-/

/-! Mirrored from `FormalConjectures/OEIS/79727.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

-- ported: inlined from `FormalConjectures/OEIS/3625.lean`, which the upstream file imports.

namespace OeisA3625

/-- A prime $p$ is in A003625 if $p \equiv 3, 5, \text{ or } 6 \pmod 7$. -/
@[well_defined if [Nat.Prime p → (0 : ℕ) < (7 : ℕ),
    Nat.Prime p → ¬p % (7 : ℕ) = (3 : ℕ) → (0 : ℕ) < (7 : ℕ),
    Nat.Prime p → ¬p % (7 : ℕ) = (3 : ℕ) → ¬p % (7 : ℕ) = (5 : ℕ) → (0 : ℕ) < (7 : ℕ)]
  by all_goals try wd_conds]
def A (p : ℕ) : Prop :=
  p.Prime ∧ (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)

open Polynomial

/-- $3$ is in the sequence A003625. -/
@[category test, AMS 11]
theorem a_3 : A 3 := by
  unfold A
  decide +native

/-- $5$ is in the sequence A003625. -/
@[category test, AMS 11]
theorem a_5 : A 5 := by
  unfold A
  decide +native

/-- $13$ is in the sequence A003625. -/
@[category test, AMS 11]
theorem a_13 : A 13 := by
  unfold A
  decide +native

/-- $17$ is in the sequence A003625. -/
@[category test, AMS 11]
theorem a_17 : A 17 := by
  unfold A
  decide +native

/-- $19$ is in the sequence A003625. -/
@[category test, AMS 11]
theorem a_19 : A 19 := by
  unfold A
  decide +native

/--
Conjecture: Represents primes $p$ where the polynomial $x^2 + x + 2$ is irreducible over $\text{GF}(p)$.
- _Federico Provvedi_, Jul 21 2018

Answer: true, the equivalence is classical (complete the square: $4(x^2+x+2) = (2x+1)^2 + 7$,
then use quadratic reciprocity).
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/oeis-a003625-irreducibility/blob/d6c9f90827805142d81eee4e3d9099c8b48cbcc8/lean/OeisA3625FC.lean#L103-L104"]
theorem conjecture (p : ℕ) (hp : p.Prime) :
    A p ↔ Irreducible (X ^ 2 + X + 2 : (ZMod p)[X]) := by
  sorry

end OeisA3625

namespace OeisA79727

/-- $a(n) = \sum_{k=0}^n \binom{2k}{k}^3$. -/
@[well_defined]
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * k) k) ^ 3

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by
  rfl

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 9 := by
  rfl

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 225 := by
  rfl

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 8225 := by
  rfl

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 351225 := by
  rfl

/--
Conjecture 1 (Peter Bala, 2024):
If prime $p$ is in A003625 then $a(p^2) \equiv 8 + p^2 \pmod{p^3}$.
-/
@[category research open, AMS 11]
theorem conjecture1 (p : ℕ) (hp : OeisA3625.A p) :
    a (p ^ 2) ≡ 8 + p ^ 2 [MOD p ^ 3] := by
  sorry

#well_defined_obligations conjecture1
attribute [well_defined] conjecture1

/--
Conjecture 2 (Peter Bala, 2024):
If prime $p$ is in A003625 then $a(p(p-1)) \equiv p^2 \pmod{p^3}$.
-/
@[category research open, AMS 11]
theorem conjecture2 (p : ℕ) (hp : OeisA3625.A p) :
    a (p * (p - 1)) ≡ p ^ 2 [MOD p ^ 3] := by
  sorry

#well_defined_obligations conjecture2
attribute [well_defined by
  exact hp.1.one_lt.le
  ] conjecture2

/--
Conjecture 3 (Peter Bala, 2024):
If prime $p$ is in A003625 then $a((p^2-1)/2) \equiv p^2 \pmod{p^4}$.
-/
@[category research open, AMS 11]
theorem conjecture3 (p : ℕ) (hp : OeisA3625.A p) :
    a ((p ^ 2 - 1) / 2) ≡ p ^ 2 [MOD p ^ 4] := by
  sorry

#well_defined_obligations conjecture3
-- Primes `≡ 3, 5, 6 mod 7` are odd, so `p ^ 2 - 1` is even.
attribute [well_defined by
  all_goals have hodd : ∀ p, OeisA3625.A p → Odd p := fun p hp =>
    hp.1.eq_two_or_odd'.resolve_left (by rintro rfl; simp [OeisA3625.A] at hp)
  all_goals first
    | exact Nat.one_le_pow _ _ hp.1.pos
    | exact even_iff_two_dvd.1 (Nat.Odd.sub_odd (hodd p hp).pow odd_one)
  ] conjecture3

/--
Conjecture 4 (Peter Bala, 2024):
If $n$ is a product of distinct primes from A003625 then $a((n-1)/2)$ is divisible by $n^2$.
-/
@[category research open, AMS 11]
theorem conjecture4 (S : Finset ℕ) (hS : ∀ p ∈ S, OeisA3625.A p) :
    (∏ p ∈ S, p) ^ 2 ∣ a ((∏ p ∈ S, p - 1) / 2) := by
  sorry

#well_defined_obligations conjecture4
-- Primes `≡ 3, 5, 6 mod 7` are odd, so their product is odd and positive.
attribute [well_defined by
  all_goals have hodd : ∀ p, OeisA3625.A p → Odd p := fun p hp =>
    hp.1.eq_two_or_odd'.resolve_left (by rintro rfl; simp [OeisA3625.A] at hp)
  all_goals have ho : Odd (∏ p ∈ S, p) :=
    Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun p hp => hodd p (hS p hp)
  all_goals first
    | exact ho.pos
    | exact even_iff_two_dvd.1 (Nat.Odd.sub_odd ho odd_one)
  ] conjecture4

end OeisA79727
