# Open quantum problems in the new design: results

The 3 files of `old/benchmark/FormalConjectures/OpenQuantumProblems/`, ported to the new design
(`new/benchmark/README.md`): 49 statement checks, and the 57 local definitions checked against
their explicit conditions where they are declared, 106 checks. `status.tsv` is the last run.

**34 of the 49 statements are certified (none with a `sorry`), 15 fail; 56 of the 57 definitions
are certified, 1 fails; every failure is triaged.** The statement verdicts are old's. No statement
is false, vacuous or weaker than intended because of junk.

## Differences from the old design

| Check | old → new | Why |
|---|---|---|
| `constantCompletion` (35, definition) | – → `junk, benign` | new checks a definition's signature: the result type `Config (n - 1) d` truncates at `n = 0`, before the condition `1 ≤ n` is available; every use has `2 ≤ n`. Old did not check signatures. |
| `IsUnbiased` (13), `ExistsAME` (35) | `well_defined_iff … if […]` → proof in `@[well_defined … by …]` | definitions are checked where they are declared; the proofs are old's (`i : Fin d` forces `d ≠ 0`; normalized states exist iff `n = 0 ∨ d ≠ 0`). |
| `IsAME` (35, definition) | – → certified (hand) | its three dumped conditions (with an elided proof `⋯`) were combined into `IsNormalized ψ → 2 ∣ n ∧ card (Config (n / 2) d) ≠ 0` (`-- port:`) |
| `combineFirst`, `rightIndex`, `reducedDensityFirst`, `HasMaximallyMixedFirstReduction` (35) | – | the dumped conditions (`m ≤ n` under guards, `well_defined% (combineFirst …)`) follow from the parameter `hm : m ≤ n` and were dropped (`-- port:`): their nested expansion made `IsAME` time out. |

The 8 statements of 13 and the 14 certified statements of 35 now need no proof of their own
(old: through the `well_defined_iff`s): they are certified by `wd_discharger` alone.

## Summary

| Outcome | Statements | Definitions |
|---|---|---|
| certified by `wd_discharger` alone (definitions: or the generated `wd_conds`) | 34 | 53 |
| certified with a hand proof | 0 | 3 (`IsUnbiased`, `IsAME`, `ExistsAME`) |
| **certified** | **34** | **56** |
| `junk, benign` | 15 (35: the floor `n / 2` for odd `n`, the intended value) | 1 (`constantCompletion`) |
| **failing** | **15** | **1** |
