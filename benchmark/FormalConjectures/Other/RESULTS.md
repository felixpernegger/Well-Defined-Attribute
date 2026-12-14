# Other (formal-conjectures): results

The 7 files of `benchmark/FormalConjectures/Other/` (source, setup and markers:
`benchmark/README.md`): 26 statement checks plus the recursive `Rule30.state` (certified on its
own), 27 checks, and the 8 local definitions checked against their explicit conditions where they
are declared, 35 checks in all. `status.tsv` is the last run
(`python3 scripts/benchmark.py run other`).

**22 of the 27 checks are certified (none with a `sorry`), 5 fail; all 8 definitions are
certified; every failure is triaged.** No statement is false, vacuous or weaker than intended
because of junk. All 5 failures are in `BeaverMathOlympiad` and benign: floor divisions that the
problems ask for, and a recurrence that keeps its own argument nonzero.

## Summary

| Outcome | Checks | Definitions |
|---|---|---|
| certified by `wd_discharger` alone (definitions: or the generated `wd_conds`) | 17 | 7 |
| certified with a named tactic (`wd_lt_tactics`, GerstenhaberThreeMatrices) | 3 | 0 |
| certified with a hand proof (SuffixPrefixAvoidance: `n ≠ 0` from `0 < n`) | 2 | 1 (`truncatedExp`) |
| **certified** | **22** | **8** |
| `junk, benign` (BeaverMathOlympiad: intended floors, a self-guarding recurrence) | 5 | 0 |
| **failing** | **5** | **0** |

Hand proofs: `truncatedExp` (`j ! ≠ 0`, `SchurTruncatedExponential`), `e · n ≠ 0` and `n ≠ 0` from
`0 < n` (`SuffixPrefixAvoidance`). `wd_lt_tactics` closes the finite rank of
`Algebra.adjoin K {A, B, …}` in a matrix algebra (`GerstenhaberThreeMatrices`, 3 checks).

## Failing checks

- **Intended truncation** (`BeaverMathOlympiad` 2, 2 variant, 4, 8): `3 * a n / 2` is the
  documented `⌊3n / 2⌋` (Antihydra), `b n / 2` and `(b n + 1) / 2` in `ℤ` the documented
  `⌊b_n / 2⌋`; in BMO#4 `(a n - 2) / 3` truncates only for `a n ≡ 1 (mod 3)`, the very event the
  problem asks about, so every term up to it is computed exactly.
- **Self-guarding recurrence** (BMO#3): `padicValNat 2 (a n)` needs `a n ≠ 0`, which follows from
  `a 0 = 2` and the recurrence itself (`a (n + 1) ≥ a n + 3`), but the obligation of the
  recurrence hypothesis cannot use that hypothesis.

## Notes on the checks

- A recurrence cannot guard itself: in `a (n + 1) = f (a n)` the obligations of `f (a n)` are
  checked without the recurrence, so an invariant it maintains (`a n ≠ 0`) is not available
  (BMO#3).
- `Rule30.state` is recursive, so it carries `@[well_defined]` (`-- ported:`) and is certified on
  its own (no obligations).
- `Module.rank_lt_aleph0` for subalgebras of finite-dimensional algebras is an instance
  (`FiniteDimensional.finiteDimensional_subalgebra`) but `grind` does not find it;
  `wd_lt_tactics` does.
- `truncatedExp` (SchurTruncatedExponential) is checked at its declaration (`j ! ≠ 0`), so
  `schur_truncatedExp_galoisGroup_equiv` is certified by `wd_discharger` alone.
