# Other (formal-conjectures) in the new design: results

The 7 files of `old/benchmark/FormalConjectures/Other/`, ported to the new design
(`new/benchmark/README.md`): 26 statement checks plus the recursive `Rule30.state` (certified on
its own), 27 checks as in old, and the 8 local definitions checked against their explicit
conditions where they are declared, 35 checks. `status.tsv` is the last run.

**22 of the 27 checks are certified (none with a `sorry`), 5 fail; all 8 definitions are
certified; every failure is triaged.** The same verdicts as old. No statement is false, vacuous
or weaker than intended because of junk.

## Differences from the old design

No verdict changed. The proof moved:

| Check | old → new | Why |
|---|---|---|
| `truncatedExp` (SchurTruncatedExponential) | `well_defined_iff … if []` → proof in `@[well_defined by …]` | definitions are checked where they are declared (`j ! ≠ 0`); `schur_truncatedExp_galoisGroup_equiv` is now certified by `wd_discharger` alone |

## Summary

| Outcome | Checks | Definitions |
|---|---|---|
| certified by `wd_discharger` alone (definitions: or the generated `wd_conds`) | 17 | 7 |
| certified with a named tactic (`wd_lt_tactics`, GerstenhaberThreeMatrices) | 3 | 0 |
| certified with a hand proof (SuffixPrefixAvoidance: `n ≠ 0` from `0 < n`) | 2 | 1 (`truncatedExp`) |
| **certified** | **22** | **8** |
| `junk, benign` (BeaverMathOlympiad: intended floors, a self-guarding recurrence) | 5 | 0 |
| **failing** | **5** | **0** |
