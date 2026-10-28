# MathOverflow problems in the new design: results

The 13 files of `old/benchmark/FormalConjectures/Mathoverflow/`, ported to the new design
(`new/benchmark/README.md`): 29 statement checks plus the recursive `Reachable.decAux` (75792,
certified on its own), 30 checks as in old, and the 21 local definitions checked against their
explicit conditions where they are declared, 51 checks. `status.tsv` is the last run.

**27 of the 30 checks are certified (none with a `sorry`), 3 fail; all 21 definitions are
certified; every failure is triaged.** The same verdicts as old. No statement is false, vacuous
or weaker than intended because of junk.

## Differences from the old design

No verdict changed. The proofs moved:

| Check | old → new | Why |
|---|---|---|
| `μ` (10799), `S` (434111) | `well_defined_iff … if []` → proof in `@[well_defined by …]` | definitions are checked where they are declared; old's proofs (`#S ≤ n` for `S ⊆ Fin n`; `nth Nat.Prime` is total, `wd_erdos`) |

## Summary

| Outcome | Checks | Definitions |
|---|---|---|
| certified by `wd_discharger` alone (definitions: or the generated `wd_conds`) | 20 | 19 |
| certified with a named tactic | 2 (434111, `wd_eventually`) | 1 (`S`, `wd_erdos`) |
| certified with a hand proof | 5 (10799 variants 2, 347178 3) | 1 (`μ`) |
| certified with a `sorry` | 0 | 0 |
| **certified** | **27** | **21** |
| `junk, benign` (10799: `logb p 0` at `F = ∅`) | 2 | 0 |
| `junk, benign (excluding)` (17560 `all_nats`: `0 ^ x` at `n = 0`) | 1 | 0 |
| **failing** | **3** | **0** |

## Tagging the asymptotic notations and `limsup` (2026-10-28)

`Asymptotics.IsBigO`, `IsLittleO`, `IsTheta`, `IsBigOWith` and `IsEquivalent` (`=O[`, `=o[`,
`=Θ[`, `~[`, and the `≪`/`≫` of formal-conjectures) are tagged with `∀ᶠ x in l, DefinedAt f x` for
both functions, `Filter.IsBoundedUnder`/`IsCoboundedUnder` likewise, and `limsup`/`liminf` (and
`blimsup`/`bliminf`) get the condition `∀ᶠ x in f, DefinedAt u x` before their boundedness
conditions. The checks use `wd_eventually` (and `wd_pointwise` before hand proofs). Certified by this:
434111 `restricted_prime_number_theorem` and `.variants.even_subsequence` (`junk, benign` before:
`n / log n` under `~[atTop]`).
