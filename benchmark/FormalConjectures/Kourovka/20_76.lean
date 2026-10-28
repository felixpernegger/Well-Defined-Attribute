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

-- port: ported from `Archive/benchmark/FormalConjectures/Kourovka/20_76.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Conjecture 20.76
by L. Pyber
*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v40)
!-/

/-! Mirrored from `FormalConjectures/Kourovka/20_76.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Kourovka/RESULTS.md` for the triage. -/

namespace Kourovka.«20.76»
/--
Let $G$ be a finite $p$-group and assume that all abelian normal subgroups of $G$
have order at most $p^k$. Is it true that every abelian subgroup of $G$ has order at most
$p^{2k}$?
-/
@[category research open, AMS 20]
theorem kourovka_20_76 : answer(sorry) ↔
    ∀ᵉ (p : ℕ) (hp : p.Prime) (G : Type) (_ : Group G) (hg : IsPGroup p G) (_ : Finite G) (k : ℕ)
    (h : ∀ H: Subgroup G, H.Normal ∧ IsMulCommutative H → Nat.card H ≤ p ^ k),
    (∀ H : Subgroup G, IsMulCommutative H → Nat.card H ≤ p ^ (2 * k)) := by
  sorry

#well_defined_obligations kourovka_20_76
attribute [well_defined by
  all_goals infer_instance
  ] kourovka_20_76

end Kourovka.«20.76»
