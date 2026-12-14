# Open quantum problems: results

The 3 files of `benchmark/FormalConjectures/OpenQuantumProblems/` (source, setup and markers:
`benchmark/README.md`; formal-conjectures commit `12eb5ac3`): 49 statement checks (the declarations
tagged `category research …`), and the 57 local definitions checked against their explicit
conditions where they are declared, 106 checks. `status.tsv` is the last run
(`python3 scripts/benchmark.py run quantum`), `triage.tsv` lists every unsolved obligation.

**34 of the 49 statements are certified (none with a `sorry`), 15 fail; 56 of the 57 definitions
are certified, 1 fails; every failure is triaged.** No statement is false, vacuous or weaker than
intended because of junk.

## Summary

| Outcome | Statements | Definitions |
|---|---|---|
| certified by `wd_discharger` alone (definitions: or the generated `wd_conds`) | 34 | 53 |
| certified with a hand proof | 0 | 3 (`IsUnbiased`, `IsAME`, `ExistsAME`) |
| **certified** | **34** | **56** |
| `junk, benign` | 15 (35: the floor `n / 2` for odd `n`, the intended value) | 1 (`constantCompletion`) |
| **failing** | **15** | **1** |

## Notes on the checks

- **13 (mutually unbiased bases)**: `IsUnbiased` uses `(d : ℝ)⁻¹`, but only under `i j : Fin d`,
  which forces `d ≠ 0`. A guard given by an inhabited index type is invisible to `grind`, so
  `IsUnbiased` has `if []` with the proof `i.pos` in its `by` block. The 8 statements are then
  certified by `wd_discharger` alone.
- **35 (absolutely maximally entangled states)**: `IsAME` takes `n / 2` (needs `2 ∣ n`) and the
  inverse dimension `(d ^ (n / 2))⁻¹` of `maximallyMixed` (needs `d ≠ 0` or `n = 0`), both only for
  normalized states, which exist iff `n = 0 ∨ d ≠ 0`. `ExistsAME n d` therefore has the condition
  `d = 0 ∨ 2 ∣ n` (hand proof in its `by` block), and every statement reduces to that
  disjunction: the 14 with even `n` are certified, the 15 with odd `n` (`AME(3, d)`, `(5, 2)`,
  `(7, ·)`, `(9, ·)`, `(11, ·)` and the classification `oqp_35`) fail on `2 ∣ n`. They are benign:
  the docstring of `IsAME` asks for subsystems of size `⌊n / 2⌋`, the standard definition.
- `IsAME` (35) is certified by hand with the condition `IsNormalized ψ → 2 ∣ n ∧ card (Config (n / 2) d) ≠ 0`.
  The conditions of `combineFirst`, `rightIndex`, `reducedDensityFirst` and
  `HasMaximallyMixedFirstReduction` (`m ≤ n` under guards, `well_defined% (combineFirst …)`) follow
  from the parameter `hm : m ≤ n`; nested expansions of such conditions make `IsAME` time out.
- `constantCompletion` (35, definition, `junk, benign`): its signature is checked too, and the
  result type `Config (n - 1) d` truncates at `n = 0`, before the condition `1 ≤ n` is available;
  every use has `2 ≤ n`.

## Findings about the checker and the tags

1. A guard given by an inhabited index type (`i : Fin d` forces `d ≠ 0`) is invisible to
   `grind`; an explicit condition with a proof in the `by` block fixes it.
2. Natural-number division that is meant as a floor is, as in the other collections, the only
   source of failures among the statements.
