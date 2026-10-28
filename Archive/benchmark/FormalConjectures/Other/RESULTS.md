# Other (formal-conjectures): results

The 7 files of `FormalConjectures/Other` (formal-conjectures commit `12eb5ac3`), one benchmark file
each, checked with `prove_well_defined` against the tags of `WellDefinedOldMathlib`. The main
statements are the declarations tagged `category research …` or `textbook`, 26 of them, plus 1
recursive local definition certified on its own (`Rule30.state`): 27 checks. `wd_discharger` is
plain (`wd_unfold`, `grind`); what it misses is proved per statement in `prove_well_defined X by …`,
or once per local definition in a `well_defined_iff … if [] := …` below it. See
`Archive/benchmark/README.md` for the setup; `status.tsv` is the last run.

**22 of the 27 checks succeed** (none with a `sorry`), **5 fail**, and **every failure is triaged**
(a comment above its check).

**No statement is false, vacuous or weaker than intended because of junk.** All 5 failures are in
`BeaverMathOlympiad` and benign: floor divisions that the problems ask for, and a recurrence that
keeps its own argument nonzero.

## Summary

| Outcome | Checks |
|---|---|
| certified by `wd_discharger` alone | 16 |
| certified with the named tactics of `Archive/WellDefinedOldBenchmark.lean` (`wd_lt_tactics`) | 3 |
| certified with a hand proof, in `prove_well_defined … by` or in a `well_defined_iff` of a local definition | 3 |
| certified with a `sorry` | 0 |
| **certified in total** | **22** |
| `junk, benign`: junk only at degenerate values or coinciding with the intended value | 5 |
| **failing in total** | **5** |

Hand proofs: `truncatedExp n if []` (`j ! ≠ 0`, `SchurTruncatedExponential`), `e · n ≠ 0` and
`n ≠ 0` from `0 < n` (`SuffixPrefixAvoidance`). `wd_lt_tactics` closes the finite rank of
`Algebra.adjoin K {A, B, …}` in a matrix algebra (`GerstenhaberThreeMatrices`, 3 checks).

## Typical failures

- **Intended truncation** (`BeaverMathOlympiad` 2, 2 variant, 4, 8): `3 * a n / 2` is the
  documented `⌊3n / 2⌋` (Antihydra), `b n / 2` and `(b n + 1) / 2` in `ℤ` the documented
  `⌊b_n / 2⌋`; in BMO#4 `(a n - 2) / 3` truncates only for `a n ≡ 1 (mod 3)`, the very event the
  problem asks about, so every term up to it is computed exactly.
- **Self-guarding recurrence** (BMO#3): `padicValNat 2 (a n)` needs `a n ≠ 0`, which follows from
  `a 0 = 2` and the recurrence itself (`a (n + 1) ≥ a n + 3`), but the obligation of the
  recurrence hypothesis cannot use that hypothesis.

## Ported

`Rule30.state` is recursive, so `@[well_defined for body]` is refused; it carries
`@[well_defined]` (`-- ported:`) and is certified on its own (no obligations), as `Gilbreath.d`.

## Findings about the checker and the tags

1. **A recurrence cannot guard itself**: in `a (n + 1) = f (a n)` the obligations of `f (a n)`
   are checked without the recurrence, so an invariant it maintains (`a n ≠ 0`) is not available
   (BMO#3).
2. **`Module.rank_lt_aleph0`** for subalgebras of finite-dimensional algebras is an instance
   (`FiniteDimensional.finiteDimensional_subalgebra`) but `grind` does not find it;
   `wd_lt_tactics` does.
