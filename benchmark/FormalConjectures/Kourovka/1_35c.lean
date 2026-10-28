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

-- port: ported from `Archive/benchmark/FormalConjectures/Kourovka/1_35c.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Conjecture 1.35(c)

by A. I. Mal'cev and L. Fuchs

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v46)
-/

/-! Mirrored from `FormalConjectures/Kourovka/1_35c.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Kourovka/RESULTS.md` for the triage. -/

namespace Kourovka.«1.35c»

/-- A relation on a group is bi-invariant if it is preserved by both left and
right multiplication. -/
@[well_defined]
def IsBiInvariant (G : Type*) [Group G] (r : G → G → Prop) : Prop :=
  (∀ g a b, r a b → r (g * a) (g * b)) ∧
  (∀ g a b, r a b → r (a * g) (b * g))

/--
`ProOrderable G` means every bi-invariant partial order extends to a
bi-invariant linear order.
-/
@[well_defined]
def ProOrderable (G : Type*) [Group G] : Prop :=
  ∀ r : G → G → Prop,
    IsPartialOrder G r →
    IsBiInvariant G r →
    ∃ s : G → G → Prop,
      IsLinearOrder G s ∧ IsBiInvariant G s ∧ ∀ x y, r x y → s x y

/--
Do there exist simple pro-orderable groups?
-/
@[category research open, AMS 20]
theorem kourovka_1_35c : answer(sorry) ↔
    ∃ (G : Type) (_ : Group G), IsSimpleGroup G ∧ ProOrderable G := by
  sorry

#well_defined_obligations kourovka_1_35c
attribute [well_defined] kourovka_1_35c

end Kourovka.«1.35c»
