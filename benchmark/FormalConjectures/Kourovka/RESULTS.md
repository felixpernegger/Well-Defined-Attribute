# Kourovka notebook: results

The 6 files of `benchmark/FormalConjectures/Kourovka/` (source, setup and markers:
`benchmark/README.md`): 8 statement checks plus the recursive `engelCommutator` (1.40, certified
on its own), 9 checks, and the 6 local definitions checked against their explicit conditions where
they are declared, 15 checks. `status.tsv` is the last run (`python3 scripts/benchmark.py run
kourovka`).

**8 of the 9 checks are certified (none with a `sorry`), 1 fails; all 6 definitions are
certified; the failure is triaged.** No statement is false, vacuous or weaker than intended
because of junk.

## Summary

| Outcome | Checks | Definitions |
|---|---|---|
| certified by `wd_discharger` alone | 6 | 6 |
| certified with a hand proof (19.25 `isOfFinOrder_of_finite`, 20.76 `infer_instance`) | 2 | 0 |
| **certified** | **8** | **6** |
| `junk, self-refuting` (1.74, `Nat.card H = p` for infinite `H`) | 1 | 0 |
| **failing** | **1** | **0** |

## Notes on the checks

- **Hand proofs**: `orderOf g` needs `IsOfFinOrder g`, which `isOfFinOrder_of_finite` gives in a
  finite group (19.25). `Nat.card H` needs `Finite ↥H`, an instance in a finite group
  (`infer_instance`, 20.76; `grind` does not close instance goals).
- **Self-refuting** (1.74, `IsTarskiMonster`): `Nat.card H = p` needs `Finite H`. For an infinite
  subgroup it is the junk `0 ≠ p`, so such subgroups violate the clause, as "order `p`" intends.
  The definition itself passes: its condition `Finite ↥H` for every proper nontrivial subgroup is
  explicit.
- **1.40**: `engelCommutator` is recursive, so it gets explicit conditions (`@[well_defined if …]`)
  and is certified below its definition (`-- ported:`), as `Gilbreath` and `Pell` in Wikipedia.
