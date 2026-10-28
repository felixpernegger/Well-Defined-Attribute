# Open quantum problems (formal-conjectures): results

The 3 files of `FormalConjectures/OpenQuantumProblems` (formal-conjectures commit `12eb5ac3`),
checked with `prove_well_defined` against the tags of `WellDefinedOldMathlib`. The main statements are
the declarations tagged `category research …`: 49 checks. See `Archive/benchmark/README.md` for the
setup; `status.tsv` is the last run, `triage.tsv` lists every unsolved obligation.

**34 of the 49 checks succeed** (none with a `sorry`), **15 fail**, and **every failure is
triaged**. **No statement is false, vacuous or weaker than intended because of junk.**

| Outcome | Checks |
|---|---|
| certified by `wd_discharger` alone | 12 (23) |
| certified with a hand proof (a `well_defined_iff` of a local definition) | 22 (13: 8, 35: 14) |
| **certified in total** | **34** |
| `junk, benign`: the floor `n / 2` for odd `n`, the intended value | 15 (35) |
| **failing in total** | **15** |

- **13 (mutually unbiased bases)**: `IsUnbiased` uses `(d : ℝ)⁻¹`, but only under `i j : Fin d`,
  which forces `d ≠ 0`. `well_defined_iff … : IsUnbiased U V if []` (proof: `i.pos`) certifies all
  8 statements.
- **35 (absolutely maximally entangled states)**: `IsAME` takes `n / 2` (needs `2 ∣ n`) and the
  inverse dimension `(d ^ (n / 2))⁻¹` of `maximallyMixed` (needs `d ≠ 0` or `n = 0`), both only for
  normalized states, which exist iff `n = 0 ∨ d ≠ 0`. So
  `well_defined_iff (n d) : ExistsAME n d if d = 0 ∨ 2 ∣ n` holds (hand proof), and every
  statement reduces to that disjunction: the 14 with even `n` are certified, the 15 with odd `n`
  (`AME(3, d)`, `(5, 2)`, `(7, ·)`, `(9, ·)`, `(11, ·)` and the classification `oqp_35`) fail on
  `2 ∣ n`. They are benign: the docstring of `IsAME` asks for subsystems of size `⌊n / 2⌋`, the
  standard definition.

## Findings about the checker and the tags

1. A guard given by an inhabited index type (`i : Fin d` forces `d ≠ 0`) is invisible to
   `grind`; one `well_defined_iff` per definition fixes it.
2. Natural-number division that is meant as a floor is, as in the other collections, the only
   source of failures here.
