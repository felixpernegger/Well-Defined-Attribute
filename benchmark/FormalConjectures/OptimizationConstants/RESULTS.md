# Optimization constants: results

The single file `benchmark/FormalConjectures/OptimizationConstants/1a.lean` (source, setup and
markers: `benchmark/README.md`): 5 statement checks and the definition `C1a`, 6 checks.
`status.tsv` is the last run
(`python3 scripts/benchmark.py run optimization`).

**All 6 checks are certified, without `sorry`.** No statement is false, vacuous or weaker than
intended because of junk.

## Summary

| Outcome | Statements | Definitions |
|---|---|---|
| certified by `wd_discharger` alone (no obligations) | 5 | 0 |
| certified with a hand proof | 0 | 1 (`C1a`) |
| **certified** | **5** | **1** |
| **failing** | **0** | **0** |

## Notes on the definitions

`C1a` is an `sSup` over constants `C` of an inequality involving another `sSup` and three
integrals. Its check is a hand proof in `@[well_defined by …]`; the 5 statements then have no
obligations. The proof shows:

- the autoconvolution `x ↦ f (t - x) f x` is integrable for `f ∈ L²` (Hölder,
  `MemLp.integrable_mul`), and `∫ f` over `[-1/4, 1/4]` exists (`L²` is locally integrable);
- the inner set `{∫ f (t - x) f x | t ∈ [-1/2, 1/2]}` is nonempty and bounded by `‖f‖₂²`
  (`integral_mul_le_Lp_mul_Lq_of_nonneg` with `p = q = 2`, translation invariance);
- the outer set contains `C = 0` (the autoconvolutions are nonnegative, `Real.sSup_nonneg`) and is
  bounded by `2`: the indicator of `[-1/4, 1/4]` has `(∫ f)² = 1/4` and every autoconvolution
  at most `∫ f = 1/2`.

The integrability of the autoconvolution is the lemma `autoconvolution_integrable` (`-- port:`);
as a `have` inside the attribute it hit the heartbeat limit.

So `C1a` is the intended constant, and the `MemLp f 2` hypothesis the docstring motivates does
make every integral and supremum in it meaningful.
