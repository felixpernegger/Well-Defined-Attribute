# Kourovka notebook (formal-conjectures): results

The 6 files of `FormalConjectures/Kourovka` (formal-conjectures commit `12eb5ac3`), checked with
`prove_well_defined` against the tags of `WellDefinedOldMathlib`. The main statements are the
declarations tagged `category research …`, 8 of them, plus the recursive local definition
`engelCommutator` (1.40) certified on its own: 9 checks. See `Archive/benchmark/README.md` for the
setup; `status.tsv` is the last run, `triage.tsv` lists every unsolved obligation.

**8 of the 9 checks succeed** (none with a `sorry`), **1 fails**, and it is triaged. **No
statement is false, vacuous or weaker than intended because of junk.**

| Outcome | Checks |
|---|---|
| certified by `wd_discharger` alone | 6 |
| certified with a hand proof | 2 |
| **certified in total** | **8** |
| `junk, self-refuting` | 1 |
| **failing in total** | **1** |

- **Hand proofs**: `orderOf g` needs `IsOfFinOrder g`, which `isOfFinOrder_of_finite` gives in
  a finite group (19.25); `Nat.card H` needs `Finite ↥H`, an instance in a finite group
  (`infer_instance`, 20.76; `grind` does not close instance goals).
- **Self-refuting** (1.74, `IsTarskiMonster`): `Nat.card H = p` needs `Finite H`; for an infinite
  subgroup it is the junk `0 ≠ p`, so such subgroups violate the clause, as "order `p`" intends.
- **Ported** (1.40): `engelCommutator` is recursive, which `for body` refuses; it gets explicit
  conditions (`@[well_defined]`) and is certified below its definition, as `Gilbreath` and `Pell`
  in Wikipedia (`-- ported:`).
