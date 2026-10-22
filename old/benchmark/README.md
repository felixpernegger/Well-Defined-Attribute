# Benchmarks for `prove_well_defined`

Warm-up before formal-conjectures: does the old design find real junk-value misformalizations?

## miniF2F (`MiniF2F/`)

Sources (downloaded once into `data/`, pinned):

| File | Source | Commit | Date |
|---|---|---|---|
| `data/minif2f_v1.jsonl` | [deepseek-ai/DeepSeek-Prover-V1.5](https://github.com/deepseek-ai/DeepSeek-Prover-V1.5) `datasets/minif2f.jsonl` | `2c4ba9119eef74d0d611f494261b2c5bae98c69a` | 2024-08-16 |
| `data/minif2f_v2s.jsonl` | [roozbeh-yz/miniF2F_v2](https://github.com/roozbeh-yz/miniF2F_v2) `datasets/miniF2F_v2s.jsonl` | `0492ceae4275794c3661b466a7effe4abd6e1237` | 2025-11-18 |

v1 is the Lean 4 miniF2F that the miniF2F-v2 paper ("miniF2F-Lean Revisited", NeurIPS 2025)
compares against. v2s is its corrected, single-answer version. v2s swaps every `split` label
relative to v1 and openai/miniF2F, so the files use v1's labels.

Files: `MiniF2F/{V1,V2s}/{Valid,Test}.lean`, 244 problems each, sorted by name and namespaced
`MiniF2F.V1` / `MiniF2F.V2s`. Each problem has its own section, containing the statement (proof
`sorry`), `#well_defined_obligations` and `prove_well_defined`.

`old/scripts/minif2f.py --migrate` generated them once and carried over the hand-edited sections of
the 50-problem pilot (`MiniF2F/selection.txt`). Since then they have been edited by hand, and the
script refuses to overwrite them without `--force`.

Benchmark-local additions, at the top of each file:

- `wd_discharger` is extended twice, with `positivity`/`norm_num` and with a hypothesis-aware
  chain (`casesm`, `Finset` membership, `omega`, `norm_cast`, `nlinarith`, `Real.log_pos`).
- `local declare_well_defined` tags for `a⁻¹` (`DivisionRing`, `ZMod n`), which
  `WellDefinedMathlib` lacks.

Markers in the files:

| Marker | Meaning |
|---|---|
| `-- ported: …` | the statement was changed by hand, only to compile with Mathlib v4.35 (`Complex.abs`, `![…]`, a missing `:`). The generator rewrites `∑ x in s` to `∑ x ∈ s` without a marker. |
| comment above `#well_defined_obligations` | triage of a failing problem; the prefix is the bucket (`JUNK`, `MISFORMALIZATION`, `junk, regression`, `junk, benign`, `self-guarding`, `order`, `intended truncation`, `tool`) |
| `prove_well_defined … by` | obligations missed by the discharger, proved by hand |
| `-- sorry: …` | an evidently true but hard obligation, closed with `sorry` |
| `-- UNRESOLVED: …` | an obligation whose truth is unclear, left failing (none at the moment) |

Run one file at a time (about 30 s and 5 GB each):

```
lake env lean -Dpp.unicode.fun=true old/benchmark/MiniF2F/V1/Valid.lean
```

`lake env lean` ignores the lakefile's options, so `autoImplicit` is on, as in the original
benchmark environment. This matters: two statements are only broken because of auto-bound
variables.

`RESULTS.md` has the triage.
