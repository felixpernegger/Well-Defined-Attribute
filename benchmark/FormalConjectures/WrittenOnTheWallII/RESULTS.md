# Written on the Wall II in the new design: results

The 48 files of `Archive/benchmark/FormalConjectures/WrittenOnTheWallII/`, ported to the new design
(`benchmark/README.md`): 48 statement checks, and the 15 local definitions checked against
their explicit conditions where they are declared, 63 checks. `status.tsv` is the last run.

**38 of the 48 statements are certified (none with a `sorry`), 10 fail, all 15 definitions are
certified; every failure is triaged.** The same verdicts as old. No statement is false, vacuous
or weaker than intended because of junk.

## Differences from the old design

No verdict changed. The proofs moved:

| Check | old → new | Why |
|---|---|---|
| `alphaCore` (101), `localIndependenceMin` (145), `havelHakimiZeroStep` (291) | `well_defined_iff … if []` → proof in `@[well_defined by …]` | definitions are checked where they are declared; the proofs are old's. 291's inner `have` (each Havel–Hakimi step shortens the list) is the lemma `havelHakimiStep_iterate_length` (`-- port:`). |
| `conjecture146`, `conjecture314` | certified → certified | obligations that were one conjunction in old (`Nonempty α ∧ radius ≠ ⊤`; `Nonempty ∧ BddAbove` of the `sSup`) arrive as separate goals; the proofs were split (`-- port:`). |

## Summary

| Outcome | Statements | Definitions |
|---|---|---|
| certified by `wd_discharger` alone (definitions: or the generated `wd_conds`) | 2 | 12 |
| certified with a hand proof (one uniform `all_goals first \| …` block per file) | 36 | 3 |
| certified with a `sorry` | 0 | 0 |
| **certified** | **38** | **15** |
| `junk, benign`: junk only at degenerate values or coinciding with the intended value | 10 | 0 |
| **failing** | **10** | **0** |

The failures and their reasons are old's: `girth` of an acyclic graph (141–144), the intended
floor (101), the documented `0` for sets with fewer than two vertices (23, 32, 65), local `let`
averages checked at every argument (32, 34), the fallback `NG ⊤ = n` (4). See
`Archive/benchmark/FormalConjectures/WrittenOnTheWallII/RESULTS.md` for the recurring side
conditions and the findings, which still apply (`grind` closes no instance goals; `indepNum`-style
boundedness obligations repeat in every file).
