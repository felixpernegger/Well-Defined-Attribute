# MathOverflow problems (formal-conjectures): results

The 13 files of `FormalConjectures/Mathoverflow` (formal-conjectures commit `12eb5ac3`), one
benchmark file each, checked with `prove_well_defined` against the tags of `WellDefinedOldMathlib`.
The main statements are the declarations tagged `category research …` or `textbook`, 29 of them,
plus 1 recursive local definition certified on its own (`Mathoverflow75792.Reachable.decAux`):
30 checks. `wd_discharger` is plain (`wd_unfold`, `grind`); what it misses is proved per statement
in `prove_well_defined X by …`, or once per local definition in a `well_defined_iff … if [] := …`
below it. See `Archive/benchmark/README.md` for the setup; `status.tsv` is the last run.

**25 of the 30 checks succeed** (none with a `sorry`), **5 fail**, and **every failure is
triaged** (a comment above its check).

**No statement is false, vacuous or weaker than intended because of junk.** All 5 failures are
benign.

## Summary

| Outcome | Checks |
|---|---|
| certified by `wd_discharger` alone | 20 |
| certified with the named tactics of `Archive/WellDefinedOldBenchmark.lean` | 0 |
| certified with a hand proof, in `prove_well_defined … by` or in a `well_defined_iff` of a local definition | 5 |
| certified with a `sorry` | 0 |
| **certified in total** | **25** |
| `junk, benign`: junk only at degenerate values, in limits, or coinciding with the intended value | 4 |
| `junk, benign (excluding)`: the junk value excludes a degenerate case the problem excludes too | 1 |
| **failing in total** | **5** |

Hand proofs: `μ p S if []` (`#S ≤ n`, 10799) and the two variants of 10799 with `μ_t(F) = 1/2`
(`0 < p < 1` from the interval, `μ_p(F) > 0` since `F ≠ ∅`); `DifferentiableAt` from
`ContDiff ℝ 1` (347178, 3 checks). `S n if []` (434111: `nth Nat.Prime` is total) leaves only the
asymptotic junk.

## Typical failures

- **`logb` of a zero measure** (10799 main statement and `discrete_isoperimetric_inequality`):
  `logb p (μ_p(F))` at the monotone family `F = ∅`; `logb p 0 = 0` gives `0 ≤ 0` (resp. `0 ≥ 0`),
  as with the intended convention `0 · log 0 = 0`. The variants with `μ_t(F) = 1/2` are certified.
- **Asymptotic contexts** (434111, 2): `n / log n` at `n = 0, 1` under `~[atTop]`.
- **`0 ^ x` for `x < 0`** (17560 `all_nats`, `excluding`): the junk `0 ^ x = 0 ∈ ℕ` makes the
  hypothesis trivially true at `n = 0`, which the problem tacitly excludes.

## Ported

`Reachable.decAux` (75792, a `Decidable`-valued recursion on fuel) is recursive, so
`@[well_defined for body]` is refused; it carries `@[well_defined]` (`-- ported:`) and is certified
on its own (no obligations), as `Gilbreath.d`.

## Findings about the checker and the tags

1. **Nested `by` blocks in `first` alternatives**: `first | exact f (by omega) | …` does not fall
   through reliably when the nested `by` fails: the elaborator's error recovery logs the error
   instead of failing the alternative, so the file reports errors. Hand proofs covering several
   goal shapes should do the side steps in tactic mode (`have h : … := …` without nested `by`).
2. **`grind` misses `ContDiff ℝ 1 f → DifferentiableAt ℝ f x`** (`ContDiff.differentiable_one`),
   a candidate for a shared tactic.
