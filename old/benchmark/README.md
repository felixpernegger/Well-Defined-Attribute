# Benchmarks for `prove_well_defined`

Warm-up before formal-conjectures: does the old design find real junk-value misformalizations?

## miniF2F (`MiniF2F/`)

Sources (downloaded once into `data/`, pinned):

| File | Source | Commit | Date |
|---|---|---|---|
| `data/minif2f_v1.jsonl` | [deepseek-ai/DeepSeek-Prover-V1.5](https://github.com/deepseek-ai/DeepSeek-Prover-V1.5) `datasets/minif2f.jsonl` | `2c4ba9119eef74d0d611f494261b2c5bae98c69a` | 2024-08-16 |
| `data/minif2f_v2s.jsonl` | [roozbeh-yz/miniF2F_v2](https://github.com/roozbeh-yz/miniF2F_v2) `datasets/miniF2F_v2s.jsonl` | `0492ceae4275794c3661b466a7effe4abd6e1237` | 2025-11-18 |

v1 is the Lean 4 miniF2F that the miniF2F-v2 paper ("miniF2F-Lean Revisited", NeurIPS 2025)
compares against. v2s is its corrected, single-answer version.

Selection (`old/scripts/minif2f.py`): 154 of the 488 problems have a formal statement that differs
between v1 and v2s and uses a partial operation (`/ √ log ⁻¹ tan % ! …`). Of these, 50 were taken
in proportion to source (`aime` 4, `amc` 10, `imo` 4, `mathd_algebra` 13, `mathd_numbertheory`
14, other 5), randomly with seed 0. The list is in `MiniF2F/selection.txt`.

- `MiniF2F/V1.lean` and `MiniF2F/V2s.lean`: the same 50 problems, one section each, with
  `#well_defined_obligations` and `prove_well_defined`. Statements are unchanged; proofs are
  `sorry`. Each file adds `positivity` / `norm_num` to `wd_discharger`. Obligations that are
  true but undischarged are proved in `prove_well_defined … by`. A comment above each failing
  problem gives its triage.
- The generator ran once. The `.lean` files are now edited by hand, and the generator refuses to
  overwrite them without `--force`.
- `RESULTS.md`: the triage.

Run, one file at a time (about 30 s and 5 GB each):

```
lake env lean -Dpp.unicode.fun=true old/benchmark/MiniF2F/V1.lean
```

`lake env lean` ignores the lakefile's options, so `autoImplicit` is on, as in the original
benchmark environment. This matters: two statements are only broken because of auto-bound
variables.
