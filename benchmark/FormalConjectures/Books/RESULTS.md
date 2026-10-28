# Books in the new design: results

The 9 files of `Archive/benchmark/FormalConjectures/Books/` (Bugeaud's *Distribution modulo one*,
Kuipers–Niederreiter, Borwein's sine series), ported to the new design
(`benchmark/README.md`): 26 statement checks (25 main statements and the recursive `mSeq`, as
in old), and 5 local definitions checked against their explicit conditions where they are
declared. `status.tsv` is the last run.

**22 of the 26 statements are certified (none with a `sorry`), 4 fail; no definition fails its own
check; every failure is triaged.** Old: 22 certified, 4 failing. No statement is false, vacuous or
weaker than intended because of junk (as in old).

## Differences from the old design

| Check | old → new | Why |
|---|---|---|
| `Problem10_6.IsGenuinelySublacunary` (definition) | – → certified (below) | `c / log n` at `n = 0, 1` (and `log` at `0`) under `∀ᶠ n in atTop` is independent of the arguments, so the definition fails itself; old reported it at `problem_10_6_variant_1`. |
| `problem_10_6_variant_1` | `junk, benign` → `junk, benign` (narrower) | still fails, on `m (n + 1) / m n` at `m 0 = 0`; triage comment updated |

Every other verdict is the old one, with the old triage comment.

## Summary

| Outcome | Statements |
|---|---|
| certified by `wd_discharger` alone | 17 |
| certified with a hand proof in `attribute [well_defined by …]` | 5 |
| **certified** | **22** |
| `junk, benign` (`mSeq`, `problem_10_6_variant_1`, `problem_10_7`) | 3 |
| `junk, self-refuting` (`problem_10_8.variants.quadratic`) | 1 |
| **failing statements** | **4** |
| failing definitions | 0 |

No edits beyond the generated port were needed.

## Tagging `Filter.Eventually` (2026-10-28)

`Filter.Eventually p f` is tagged `if [∀ᶠ x in f, DefinedAt p x]`, so the obligations of a
`∀ᶠ x in atTop, P x` concern large `x` only. The checks use `wd_eventually` and, before hand
proofs written for the pointwise obligations, `wd_pointwise`. Certified by this: the definition
`Problem10_6.IsGenuinelySublacunary` (`junk, benign` before: `c / log n` at `n = 0, 1`).
