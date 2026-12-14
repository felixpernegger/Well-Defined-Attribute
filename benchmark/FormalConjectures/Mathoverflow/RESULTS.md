# MathOverflow problems: results

The 13 files of `benchmark/FormalConjectures/Mathoverflow/` (source, setup and markers:
`benchmark/README.md`): 29 statement checks plus the recursive `Reachable.decAux` (75792, certified
on its own), 30 checks, and the 21 local definitions checked against their explicit conditions
where they are declared, 51 checks in all. `status.tsv` is the last run
(`python3 scripts/benchmark.py run mathoverflow`).

**27 of the 30 checks are certified (none with a `sorry`), 3 fail; all 21 definitions are
certified; every failure is triaged.** No statement is false, vacuous or weaker than intended
because of junk.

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

Hand proofs: the two variants of 10799 with `μ_t(F) = 1/2` (`0 < p < 1` from the interval,
`μ_p(F) > 0` since `F ≠ ∅`); `DifferentiableAt` from `ContDiff ℝ 1` (347178, 3 checks). Of the
definitions, `μ` (10799) is proved by hand (`#S ≤ n` for `S ⊆ Fin n`) and `S` (434111) by
`wd_erdos` (`nth Nat.Prime` is total), which leaves only the asymptotic junk.

## Failing checks

- **`logb` of a zero measure** (10799 main statement and `discrete_isoperimetric_inequality`,
  benign): `logb p (μ_p(F))` at the monotone family `F = ∅`; `logb p 0 = 0` gives `0 ≤ 0` (resp.
  `0 ≥ 0`), as with the intended convention `0 · log 0 = 0`. The variants with `μ_t(F) = 1/2` are
  certified.
- **`0 ^ x` for `x < 0`** (17560 `all_nats`, `excluding`): the junk `0 ^ x = 0 ∈ ℕ` makes the
  hypothesis trivially true at `n = 0`, which the problem tacitly excludes.

## Notes on the checks

- `Reachable.decAux` (75792, a `Decidable`-valued recursion on fuel) is recursive, so it carries
  `@[well_defined]` (`-- ported:`) and is certified on its own (no obligations).
- Nested `by` blocks in `first` alternatives: `first | exact f (by omega) | …` does not fall
  through reliably when the nested `by` fails, because the elaborator's error recovery logs the
  error instead of failing the alternative, so the file reports errors. Hand proofs covering
  several goal shapes should do the side steps in tactic mode (`have h : … := …` without nested
  `by`).
- `grind` misses `ContDiff ℝ 1 f → DifferentiableAt ℝ f x` (`ContDiff.differentiable_one`), a
  candidate for a shared tactic.

## Tagging the asymptotic notations and `limsup`

`Asymptotics.IsBigO`, `IsLittleO`, `IsTheta`, `IsBigOWith` and `IsEquivalent` (`=O[`, `=o[`,
`=Θ[`, `~[`, and the `≪`/`≫` of formal-conjectures) are tagged with `∀ᶠ x in l, DefinedAt f x` for
both functions, `Filter.IsBoundedUnder`/`IsCoboundedUnder` likewise, and `limsup`/`liminf` (and
`blimsup`/`bliminf`) get the condition `∀ᶠ x in f, DefinedAt u x` before their boundedness
conditions. The checks use `wd_eventually` (and `wd_pointwise` before hand proofs). This certifies
434111 `restricted_prime_number_theorem` and `.variants.even_subsequence`, whose `n / log n` under
`~[atTop]` would otherwise be `junk, benign`.
