# Books (formal-conjectures): results

The 9 files of `FormalConjectures/Books` (formal-conjectures commit `12eb5ac3`, one subfolder per
book: Bugeaud's *Distribution modulo one*, Kuipers–Niederreiter's *Uniform distribution of
sequences*, and Borwein's sine series), one benchmark file each, checked with `prove_well_defined`
against the tags of `WellDefinedOldMathlib`. The main statements are the declarations tagged
`category research …` or `textbook`, 25 of them, plus the recursive local definition `mSeq`
certified on its own: 26 checks. See `Archive/benchmark/README.md` for the setup; `status.tsv` is the
last run.

**22 of the 26 checks succeed** (none with a `sorry`), **4 fail**, and **every failure is
triaged** (a comment above its check).

**No statement is false, vacuous or weaker than intended because of junk.**

## Summary

| Outcome | Checks |
|---|---|
| certified by `wd_discharger` alone | 17 |
| certified with the named tactics of `Archive/WellDefinedOldBenchmark.lean` | 0 |
| certified with a hand proof in `prove_well_defined … by` | 5 |
| certified with a `sorry` | 0 |
| **certified in total** | **22** |
| `junk, benign`: junk only at degenerate values, in limits, or coinciding with the intended value | 3 |
| `junk, self-refuting`: the junk value falsifies the hypothesis containing it | 1 |
| **failing in total** | **4** |

Hand proofs: `positivity` for `↑↑n ≠ 0` with `n : ℕ+` (BorweinSineSeries), the `rpow` side
condition `↑n = 0 → 0 ≤ -c` from `2 ≤ n` (`waldschmidt`), boundedness of `Int.fract` for its
`limsup` (10.5), nonemptiness and the lower bound `0` of the `sInf` set (10.8), and for the
`liminf` of `q |q|_p ‖q ξ‖` (10.8, exceptional set) coboundedness from `q = p ^ N`, where
`q |q|_p = 1`.

## Failures

- `mSeq` (10.6, benign): `1 / log n` at `n = 0, 1`, where the book's recursion
  `m (n+1) = ⌈m n (1 + 1 / log n)⌉` divides by zero as well; the junk gives `m₁ = m₂ = 2`. Only test
  lemmas use `mSeq`.
- `problem_10_6_variant_1` (benign): `c / log n` at `n = 0, 1` and `m (n + 1) / m n` at `m 0 = 0`,
  under `∀ᶠ n in atTop`.
- `problem_10_7` (benign): `ε / α` at `α = 0`; it only serves `M < 0`, and every `M ≥ 0` asks for
  `α > M ≥ 0` anyway.
- `problem_10_8.variants.quadratic` (self-refuting): `minpoly ℚ ξ = 0` for transcendental `ξ`,
  whose `natDegree 0` falsifies `natDegree = 2`.

## Edits

- `-- ported:` `mSeq` is recursive, so `@[well_defined]` instead of `for body`, with its own check
  (10.6). In `fract_three_halves_pow_injective` (Equidistribution, a test lemma) `simp` no longer
  closes `1 - 0 = 0` in `ZMod 2`; `simp only […]` and `decide` instead.

## Findings about the checker and the tags

1. `grind` misses `↑n = 0 → 0 ≤ -c` from `2 ≤ n` (a cast), as in Arxiv; `norm_cast at h; omega`.
2. The `limsup`/`liminf` tags (`IsBoundedUnder`, `IsCoboundedUnder`) are often provable from
   bounds of the sequence (`Int.fract`, nonnegative terms): `Filter.isBoundedUnder_of`,
   `Filter.isCoboundedUnder_le_of_le`, `Filter.IsCobounded.of_frequently_le`. A named tactic for the
   first two would help.
