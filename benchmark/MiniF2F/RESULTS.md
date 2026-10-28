# miniF2F in the new design: results

The four files of `MiniF2F/` (v1 and v2s, valid and test splits; 244 problems each), ported from
`Archive/benchmark/MiniF2F/` (see `benchmark/README.md`). The statements have no local
definitions, so the port only replaced `prove_well_defined X [by tac]` by
`attribute [well_defined [by tac]] X`; the files keep their local `wd_discharger` extensions,
as in the old design.

**The results are identical to the old design** (`Archive/benchmark/RESULTS.md`): the same
statements fail — 39 in v1 (15 valid, 24 test) and 59 in v2s (31 valid, 28 test) — every one
with its old triage comment, and every statement certified in old is certified here, with the
same hand proofs and the same 5 sorries. For the buckets, the misformalizations found and the
per-problem table see `Archive/benchmark/RESULTS.md`.

| File | Failing | Sorries |
|---|---|---|
| `V1/Valid` | 15 | 2 |
| `V1/Test` | 24 | 0 |
| `V2s/Valid` | 31 | 2 |
| `V2s/Test` | 28 | 1 |
