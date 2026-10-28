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
import WellDefinedOldBenchmark

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Conjectures associated with A109905

$a(n)$ is the greatest prime of the form $k(n-k)+1$, where $k$ can take values from
$1$ to $\lfloor n/2 \rfloor$. $a(n)=0$ if no such prime exists.

*References:*
- [A109905](https://oeis.org/A109905)
-/

/-! Mirrored from `FormalConjectures/OEIS/109905.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA109905

/--
$a(n)$ is the greatest prime of the form $k(n-k)+1$, where $k$ can take values
from $1$ to $\lfloor n/2 \rfloor$.
$a(n) = 0$ if no such prime exists.
-/
@[well_defined for body]
def a (n : ℕ) : ℕ :=
  (Finset.Icc 1 (n / 2))
  |>.image (fun k => k * (n - k) + 1)
  |>.filter Nat.Prime
  |>.sup id

-- The tag of `/` on `ℕ` asks for `2 ∣ n` in `n / 2`, where the floor `⌊n / 2⌋` is intended.
well_defined_iff (n : ℕ) : a n if 2 ∣ n := by
  intro n
  wd_unfold
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, by norm_num, fun _ => h, fun _ => by norm_num, fun x hx => ?_, fun _ _ => h,
      fun _ _ => by norm_num, fun _ x hx => ?_, fun _ _ => trivial⟩ <;>
    · simp only [Finset.mem_Icc] at hx
      omega

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 5 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 7 := by decide

/--
$a(n) = 0$ for $n = 1$, $6$, $30$ and $54$. Are there any others?
-/
@[category research open, AMS 11]
theorem conjecture :
    answer(sorry) ↔ ∃ n : ℕ, n > 0 ∧ a n = 0 ∧ n ∉ ({1, 6, 30, 54} : Finset ℕ) := by
  sorry

-- junk, benign: intended truncation; `n / 2` is the intended floor `⌊n / 2⌋` (docstring), and the
-- tag of `/` on `ℕ` asks for `2 ∣ n`. (`a n = 0` for "no such prime" is the empty `sup`, as the
-- docstring intends.)
#well_defined_obligations conjecture
prove_well_defined conjecture

end OeisA109905
