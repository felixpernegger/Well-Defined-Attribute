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

-- port: ported from `old/benchmark/FormalConjectures/ErdosProblems/1188.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 1188

*Reference:* [erdosproblems.com/1188](https://www.erdosproblems.com/1188)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/1188.lean` (formal-conjectures) by
`old/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`old/benchmark/README.md` for the source and the markers, and
`old/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos1188

open Filter
open scoped Topology

/-- A congruence class `(n, a)` represents `a (mod n)`. -/
@[well_defined]
abbrev CongruenceClass := ℕ × ℕ

/-- The modulus is `> 1` and the residue is reduced. -/
@[well_defined]
def ValidClass (c : CongruenceClass) : Prop := 2 ≤ c.1 ∧ c.2 < c.1

/-- `z` lies in the class `(n, a)`. -/
@[well_defined if [(↑c.1 : ℤ) ≠ (0 : ℤ)]
  by all_goals try wd_conds]
def Satisfies (z : ℤ) (c : CongruenceClass) : Prop := z % (c.1 : ℤ) = (c.2 : ℤ)

/-- Every integer satisfies some congruence of `S`. -/
@[well_defined if [∀ (z : ℤ), ∀ c ∈ S, well_defined% (Erdos1188.Satisfies z c)]
  by all_goals try wd_conds]
def Covers (S : Finset CongruenceClass) : Prop := ∀ z : ℤ, ∃ c ∈ S, Satisfies z c

/-- No two classes of `S` share a modulus. -/
@[well_defined]
def HasDistinctModuli (S : Finset CongruenceClass) : Prop :=
  ∀ ⦃c₁⦄, c₁ ∈ S → ∀ ⦃c₂⦄, c₂ ∈ S → c₁.1 = c₂.1 → c₁ = c₂

/-- A minimal distinct covering system: valid classes with distinct moduli that
cover `ℤ`, with no proper subset already covering. -/
@[well_defined if [(∀ c ∈ S, Erdos1188.ValidClass c) → Erdos1188.HasDistinctModuli S → well_defined% (Erdos1188.Covers S),
    (∀ c ∈ S, Erdos1188.ValidClass c) → Erdos1188.HasDistinctModuli S → Erdos1188.Covers S → ∀ T ⊂ S, well_defined% (Erdos1188.Covers T)]
  by all_goals try wd_conds]
def IsMinimalDistinctCoveringSystem (S : Finset CongruenceClass) : Prop :=
  (∀ c ∈ S, ValidClass c) ∧ HasDistinctModuli S ∧ Covers S ∧
    ∀ T : Finset CongruenceClass, T ⊂ S → ¬ Covers T

/-- All classes `(n, a)` with `2 ≤ n ≤ x` and `a < n`. -/
@[well_defined]
def ClassesUpTo (x : ℕ) : Finset CongruenceClass :=
  (Finset.Icc 2 x).biUnion fun n => (Finset.range n).image fun a => (n, a)

open scoped Classical in
/-- `F(x)`: the number of minimal distinct covering systems all of whose moduli
lie in `[1, x]`. -/
@[well_defined if [well_defined% (Erdos1188.ClassesUpTo x),
    ∀ (x_1 : Finset Erdos1188.CongruenceClass), well_defined% (Erdos1188.ClassesUpTo x),
    ∀ x_1 ∈ (Erdos1188.ClassesUpTo x).powerset, well_defined% (Erdos1188.IsMinimalDistinctCoveringSystem x_1)]
  by all_goals try wd_conds]
noncomputable def coveringCount (x : ℕ) : ℕ :=
  ((ClassesUpTo x).powerset.filter IsMinimalDistinctCoveringSystem).card

/--
Call a set of distinct integers $1<n_1<\cdots<n_k$ with associated congruence
classes $a_i\pmod{n_i}$ a distinct covering system if every integer satisfies at
least one of these congruences. A minimal distinct covering system is one such
that no proper subset forms a covering system. Let $F(x)$ count the number of
minimal distinct covering systems with all moduli in $[1,x]$. Estimate $F(x)$.

The estimate is `log(log F(x)) / log x → 1`.
-/
@[category research solved, AMS 11, formal_proof using lean4 at "https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-1188/Research/SparseAsymptotic.lean"]
theorem erdos_1188 :
    Tendsto (fun x : ℕ => Real.log (Real.log (coveringCount x : ℝ)) / Real.log (x : ℝ))
      atTop (𝓝 1) := by
  sorry

#well_defined_obligations erdos_1188
attribute [well_defined] erdos_1188

end Erdos1188
