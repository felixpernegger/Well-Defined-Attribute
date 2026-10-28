# Hilbert's problems (formal-conjectures): results

The 2 files of `FormalConjectures/HilbertProblems` (formal-conjectures commit `12eb5ac3`), checked
with `prove_well_defined` against the tags of `WellDefinedOldMathlib`: 9 main statements (tagged
`category research …` or `textbook`). See `Archive/benchmark/README.md` for the setup; `status.tsv` is
the last run.

**All 9 checks succeed with `wd_discharger` alone**, without a `sorry`.

| Problem | Checks | |
|---|---|---|
| 5 (Hilbert–Smith conjecture and the fifth problem) | 5 | no well-definedness obligations at all |
| 17 (sums of squares of rational functions, the Motzkin polynomial) | 4 | the obligations (the predicates of the local definitions `f` and `Hilbert17thProblemHomogenousPoly`) are discharged |
