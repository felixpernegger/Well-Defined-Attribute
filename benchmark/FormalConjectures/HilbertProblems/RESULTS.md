# Hilbert's problems in the new design: results

The 2 files of `Archive/benchmark/FormalConjectures/HilbertProblems/`, ported to the new design
(`benchmark/README.md`): 9 statement checks and the 2 local definitions of 17 (`f`,
`Hilbert17thProblemHomogenousPoly`), 11 checks. `status.tsv` is the last run.

**All 11 checks are certified with `wd_discharger` alone**, without a `sorry`. The same verdicts
as old.

| Problem | Statements | Definitions | |
|---|---|---|---|
| 5 (Hilbert–Smith conjecture and the fifth problem) | 5 | 0 | no well-definedness obligations at all |
| 17 (sums of squares of rational functions, the Motzkin polynomial) | 4 | 2 | the definitions are checked where they are declared and pass |

## Differences from the old design

None: the port compiled and passed unchanged. The obligations of the local definitions, which old
discharged at the statements (through their `WellDefinedAt` predicates), are discharged at the
definitions.
