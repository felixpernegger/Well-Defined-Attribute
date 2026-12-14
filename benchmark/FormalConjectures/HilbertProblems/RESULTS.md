# Hilbert's problems: results

The 2 files of `benchmark/FormalConjectures/HilbertProblems/` (source, setup and markers:
`benchmark/README.md`): 9 statement checks and the 2 local definitions of 17 (`f`,
`Hilbert17thProblemHomogenousPoly`), 11 checks. `status.tsv` is the last run (`python3
scripts/benchmark.py run hilbert`).

**All 11 checks are certified with `wd_discharger` alone**, without a `sorry`.

| Problem | Statements | Definitions | |
|---|---|---|---|
| 5 (Hilbert–Smith conjecture and the fifth problem) | 5 | 0 | no well-definedness obligations at all |
| 17 (sums of squares of rational functions, the Motzkin polynomial) | 4 | 2 | the definitions are checked where they are declared and pass |
