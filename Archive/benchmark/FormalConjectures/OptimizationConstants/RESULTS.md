# Optimization constants (formal-conjectures): results

The single file `FormalConjectures/OptimizationConstants/1a.lean` (formal-conjectures commit
`12eb5ac3`), checked with `prove_well_defined` against the tags of `WellDefinedOldMathlib`. The main
statements are the declarations tagged `category research …`: 5 checks. See
`Archive/benchmark/README.md` for the setup; `status.tsv` is the last run.

**All 5 checks succeed**, without `sorry`. **No statement is false, vacuous or weaker than
intended because of junk.**

| Outcome | Checks |
|---|---|
| certified by `wd_discharger` alone | 0 |
| certified with a hand proof (`well_defined_iff : C1a if []`) | 5 |
| **certified in total** | **5** |
| **failing in total** | **0** |

`C1a` is an `sSup` over constants `C` of an inequality involving another `sSup` and three
integrals; its conditions are proved once, in `well_defined_iff : C1a if []` below the definition:

- the autoconvolution `x ↦ f (t - x) f x` is integrable for `f ∈ L²` (Hölder,
  `MemLp.integrable_mul`), and `∫ f` over `[-1/4, 1/4]` exists (`L²` is locally integrable);
- the inner set `{∫ f (t - x) f x | t ∈ [-1/2, 1/2]}` is nonempty and bounded by `‖f‖₂²`
  (`integral_mul_le_Lp_mul_Lq_of_nonneg` with `p = q = 2`, translation invariance);
- the outer set contains `C = 0` (the autoconvolutions are nonnegative, `Real.sSup_nonneg`) and is
  bounded by `2`: the indicator of `[-1/4, 1/4]` has `(∫ f)² = 1/4` and every autoconvolution
  at most `∫ f = 1/2`.

So `C1a` is the intended constant, and the `MemLp f 2` hypothesis the docstring motivates does
make every integral and supremum in it meaningful.
