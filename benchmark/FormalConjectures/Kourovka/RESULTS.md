# Kourovka notebook in the new design: results

The 6 files of `Archive/benchmark/FormalConjectures/Kourovka/`, ported to the new design
(`benchmark/README.md`): 8 statement checks plus the recursive `engelCommutator` (1.40,
certified on its own), 9 checks as in old, and the 6 local definitions checked against their
explicit conditions where they are declared, 15 checks. `status.tsv` is the last run.

**8 of the 9 checks are certified (none with a `sorry`), 1 fails; all 6 definitions are
certified; the failure is triaged.** The same verdicts as old. No statement is false, vacuous or
weaker than intended because of junk.

## Differences from the old design

None: every verdict and proof is old's. The definitions (e.g. `IsTarskiMonster`, whose condition
`Finite ↥H` for every proper nontrivial subgroup is explicit now) are checked where they are
declared and pass.

## Summary

| Outcome | Checks | Definitions |
|---|---|---|
| certified by `wd_discharger` alone | 6 | 6 |
| certified with a hand proof (19.25 `isOfFinOrder_of_finite`, 20.76 `infer_instance`) | 2 | 0 |
| **certified** | **8** | **6** |
| `junk, self-refuting` (1.74, `Nat.card H = p` for infinite `H`) | 1 | 0 |
| **failing** | **1** | **0** |
