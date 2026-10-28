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

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/Transcendental.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Open questions on transcendence of numbers

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Transcendental_number)
-/

/-! Mirrored from `FormalConjectures/Wikipedia/Transcendental.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

open Real

namespace Transcendental

/--
$e + \pi$ is transcendental.
-/
@[category research open, AMS 11 33]
theorem exp_add_pi_transcendental : Transcendental ℚ (exp 1 + π) := by
  sorry

#well_defined_obligations exp_add_pi_transcendental
attribute [well_defined] exp_add_pi_transcendental

/--
$e\pi$ is transcendental.
-/
@[category research open, AMS 11 33]
theorem exp_mul_pi_transcendental : Transcendental ℚ (exp 1 * π) := by
  sorry

#well_defined_obligations exp_mul_pi_transcendental
attribute [well_defined] exp_mul_pi_transcendental

/--
$e^{\pi^2}$ is transcendental.
-/
@[category research open, AMS 11 33]
theorem exp_pow_pi_sq_transcendental : Transcendental ℚ (exp (π ^ 2)) := by
  sorry

#well_defined_obligations exp_pow_pi_sq_transcendental
attribute [well_defined] exp_pow_pi_sq_transcendental

/--
$e^e$ is transcendental.
-/
@[category research open, AMS 11 33]
theorem exp_exp_transcendental : Transcendental ℚ (exp (exp 1)) := by
  sorry

#well_defined_obligations exp_exp_transcendental
attribute [well_defined] exp_exp_transcendental

/--
$\pi^e$ is transcendental.
-/
@[category research open, AMS 11 33]
theorem pi_pow_exp_transcendental : Transcendental ℚ (π ^ (exp 1)) := by
  sorry

#well_defined_obligations pi_pow_exp_transcendental
attribute [well_defined by
  all_goals wd_arith
  ] pi_pow_exp_transcendental

/--
$\pi^{\sqrt{2}}$ is transcendental.
-/
@[category research open, AMS 11 33]
theorem pi_pow_sqrt_two_transcendental : Transcendental ℚ (π ^ √2) := by
  sorry

#well_defined_obligations pi_pow_sqrt_two_transcendental
attribute [well_defined by
  all_goals wd_arith
  ] pi_pow_sqrt_two_transcendental

/--
$\pi^{\pi}$ is transcendental.
-/
@[category research open, AMS 11 33]
theorem pi_pow_pi_transcendental : Transcendental ℚ (π ^ π) := by
  sorry

#well_defined_obligations pi_pow_pi_transcendental
attribute [well_defined by
  all_goals wd_arith
  ] pi_pow_pi_transcendental

/--
$\pi^{\pi^{\pi}}$ is transcendental.
-/
@[category research open, AMS 11 33]
theorem pi_pow_pi_pow_pi_transcendental : Transcendental ℚ (π ^ (π ^ π)) := by
  sorry

#well_defined_obligations pi_pow_pi_pow_pi_transcendental
attribute [well_defined by
  all_goals wd_arith
  ] pi_pow_pi_pow_pi_transcendental

/--
$\pi^{\pi^{\pi^\pi}}$ is transcendental.
-/
@[category research open, AMS 11 33]
theorem pi_pow_pi_pow_pi_pow_pi_transcendental : Transcendental ℚ (π ^ (π ^ (π ^ π))) := by
  sorry

#well_defined_obligations pi_pow_pi_pow_pi_pow_pi_transcendental
attribute [well_defined by
  all_goals wd_arith
  ] pi_pow_pi_pow_pi_pow_pi_transcendental

/--
$\pi^{\pi^{\pi^\pi}}$ is not an integer.

This would follow from $\pi^{\pi^{\pi^\pi}}$ being transcendental,
but this formulation is of interest in its own right,
as it could in principle be proven by direct computation.

*Reference:* [YouTube](https://www.youtube.com/watch?v=BdHFLfv-ThQ)
-/
@[category research open, AMS 11 33]
theorem pi_pow_pi_pow_pi_pow_pi_not_integer : ¬ ∃ (n : ℤ), π ^ π ^ π ^ π = n := by
  sorry

#well_defined_obligations pi_pow_pi_pow_pi_pow_pi_not_integer
attribute [well_defined by
  all_goals wd_arith
  ] pi_pow_pi_pow_pi_pow_pi_not_integer

/--
$\log(\pi)$ is transcendental.
-/
@[category research open, AMS 11 33]
theorem rlog_pi_transcendental : Transcendental ℚ (log π) := by
  sorry

#well_defined_obligations rlog_pi_transcendental
attribute [well_defined by
  all_goals wd_arith
  ] rlog_pi_transcendental

/--
$\log(\log(2))$ is transcendental.
-/
@[category research open, AMS 11 33]
theorem rlog_rlog_two_transcendental : Transcendental ℚ ((2 : ℝ).log.log) := by
  sorry

#well_defined_obligations rlog_rlog_two_transcendental
attribute [well_defined by
  all_goals wd_arith
  ] rlog_rlog_two_transcendental

/--
$\sin(e)$ is transcendental.
-/
@[category research open, AMS 11 33]
theorem sin_exp_transcendental : Transcendental ℚ (Real.sin (exp 1)) := by
  sorry

#well_defined_obligations sin_exp_transcendental
attribute [well_defined] sin_exp_transcendental

/--
At least one of $\pi + e$ and $\pi e$ is transcendental.
-/
@[category textbook, AMS 11,
  formal_proof using lean4 at
    "https://github.com/Aegis-Omega/AEGIS-OMEGA/blob/6703489001e7374c5fd963dc5f8e98c34ea567cb/research/formal-conjectures-pilot/ExpTranscendence.lean#L149-L153"]
theorem exp_add_pi_or_exp_add_mul_transcendental :
    Transcendental ℚ (π + rexp 1) ∨ Transcendental ℚ (π * exp 1) := by
  sorry

#well_defined_obligations exp_add_pi_or_exp_add_mul_transcendental
attribute [well_defined] exp_add_pi_or_exp_add_mul_transcendental

/--
At least one of the Euler–Mascheroni constant $\gamma$ and the Gompertz constant $\delta$ is
transcendental.

[Ri12] Rivoal, T. (2012). On the arithmetic nature of the values of the gamma function, Euler's
constant, and Gompertz's constant. Michigan Mathematical Journal, 61(2), 239–254.
-/
@[category research solved, AMS 11 33]
theorem transcendental_eulerMascheroniConstant_or_gompertzConstant :
    Transcendental ℚ eulerMascheroniConstant ∨ Transcendental ℚ gompertzConstant := by
  sorry

#well_defined_obligations transcendental_eulerMascheroniConstant_or_gompertzConstant
attribute [well_defined] transcendental_eulerMascheroniConstant_or_gompertzConstant

/--
The Catalan constant $G$ is transcendental.
-/
@[category research open, AMS 11 33]
theorem transcendental_catalanConstant : Transcendental ℚ catalanConstant := by
  sorry

#well_defined_obligations transcendental_catalanConstant
attribute [well_defined] transcendental_catalanConstant

/--
The Gompertz constant $\delta$ is transcendental.
-/
@[category research open, AMS 33]
theorem transcendental_gompertzConstant : Transcendental ℚ gompertzConstant := by
  sorry

#well_defined_obligations transcendental_gompertzConstant
attribute [well_defined] transcendental_gompertzConstant

/--
$\Gamma(1/2)$ is transcendental.

[Ch84] Chudnovsky, G. (1984). Contributions to the theory of transcendental numbers.
-/
@[category research solved, AMS 33]
theorem transcendental_gamma_one_div_two : Transcendental ℚ (1 / 2 : ℝ).Gamma := by
  sorry

#well_defined_obligations transcendental_gamma_one_div_two
attribute [well_defined by
  all_goals wd_leaves
  ] transcendental_gamma_one_div_two

/--
$\Gamma(1/3)$ is transcendental.

[Ch84] Chudnovsky, G. (1984). Contributions to the theory of transcendental numbers.
-/
@[category research solved, AMS 33]
theorem transcendental_gamma_one_div_three : Transcendental ℚ (1 / 3 : ℝ).Gamma := by
  sorry

#well_defined_obligations transcendental_gamma_one_div_three
attribute [well_defined by
  all_goals wd_leaves
  ] transcendental_gamma_one_div_three

/--
$\Gamma(1/4)$ is transcendental.

[Ch84] Chudnovsky, G. (1984). Contributions to the theory of transcendental numbers.
-/
@[category research solved, AMS 33]
theorem transcendental_gamma_one_div_four : Transcendental ℚ (1 / 4 : ℝ).Gamma := by
  sorry

#well_defined_obligations transcendental_gamma_one_div_four
attribute [well_defined by
  all_goals wd_leaves
  ] transcendental_gamma_one_div_four

/--
$\Gamma(1/6)$ is transcendental.

[Ch84] Chudnovsky, G. (1984). Contributions to the theory of transcendental numbers.
-/
@[category research solved, AMS 33]
theorem transcendental_gamma_one_div_six : Transcendental ℚ (1 / 6 : ℝ).Gamma := by
  sorry

#well_defined_obligations transcendental_gamma_one_div_six
attribute [well_defined by
  all_goals wd_leaves
  ] transcendental_gamma_one_div_six

/--
$\Gamma(1/n)$ for `n ≥ 2` is transcendental.
-/
@[category research open, AMS 33]
theorem transcendental_gamma_one_div (n : ℕ) (hn : 2 ≤ n) : Transcendental ℚ (1 / n : ℝ).Gamma := by
  sorry

#well_defined_obligations transcendental_gamma_one_div
attribute [well_defined by
  all_goals first | wd_arith | wd_leaves
  ] transcendental_gamma_one_div

end Transcendental
