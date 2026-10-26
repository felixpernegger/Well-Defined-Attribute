# Optimization constants in the new design: results

The single file `old/benchmark/FormalConjectures/OptimizationConstants/1a.lean`, ported to the
new design (`new/benchmark/README.md`): 5 statement checks and the definition `C1a`, 6 checks.
`status.tsv` is the last run.

**All 6 checks are certified, without `sorry`.** The same verdicts as old. No statement is false,
vacuous or weaker than intended because of junk.

## Differences from the old design

No verdict changed. The proof moved:

| Check | old → new | Why |
|---|---|---|
| `C1a` | `well_defined_iff : C1a if []` → proof in `@[well_defined by …]` | the constant is checked where it is declared, with old's proof (integrability of the autoconvolution by Hölder, nonemptiness and boundedness of both suprema); its inner `have` is the lemma `autoconvolution_integrable` (`-- port:`: as a `have` inside the attribute it hit the heartbeat limit) |
| the 5 statements | hand proof (via the `well_defined_iff`) → no obligations | `C1a` has no conditions |

## Summary

| Outcome | Statements | Definitions |
|---|---|---|
| certified by `wd_discharger` alone (no obligations) | 5 | 0 |
| certified with a hand proof | 0 | 1 (`C1a`) |
| **certified** | **5** | **1** |
| **failing** | **0** | **0** |
