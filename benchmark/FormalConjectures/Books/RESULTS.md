# Books: results

The 9 files of `benchmark/FormalConjectures/Books/` (Bugeaud's *Distribution modulo one*,
Kuipers–Niederreiter's *Uniform distribution of sequences*, Borwein's sine series; source, setup and
markers: `benchmark/README.md`): 26 statement checks (25 main statements and the recursive `mSeq`),
and 5 local definitions checked against their explicit conditions where they are declared.
`status.tsv` is the last run (`python3 scripts/benchmark.py run books`).

**22 of the 26 statements are certified (none with a `sorry`), 4 fail; no definition fails its own
check; every failure is triaged.** No statement is false, vacuous or weaker than intended because
of junk.

## Summary

| Outcome | Statements |
|---|---|
| certified by `wd_discharger` alone | 17 |
| certified with a hand proof in `attribute [well_defined by …]` | 5 |
| **certified** | **22** |
| `junk, benign` (`mSeq`, `problem_10_6_variant_1`, `problem_10_7`) | 3 |
| `junk, self-refuting` (`problem_10_8.variants.quadratic`) | 1 |
| **failing statements** | **4** |
| failing definitions | 0 |

Hand proofs: `positivity` for `↑↑n ≠ 0` with `n : ℕ+` (BorweinSineSeries), the `rpow` side
condition `↑n = 0 → 0 ≤ -c` from `2 ≤ n` (`waldschmidt`), boundedness of `Int.fract` for its
`limsup` (10.5), nonemptiness and the lower bound `0` of the `sInf` set (10.8), and for the
`liminf` of `q |q|_p ‖q ξ‖` (10.8, exceptional set) coboundedness from `q = p ^ N`, where
`q |q|_p = 1`.

## Failing checks

- `mSeq` (10.6, benign): `1 / log n` at `n = 0, 1`, where the book's recursion
  `m (n+1) = ⌈m n (1 + 1 / log n)⌉` divides by zero as well; the junk gives `m₁ = m₂ = 2`. Only test
  lemmas use `mSeq`. It is recursive, so it carries `@[well_defined]` and its own check.
- `problem_10_6_variant_1` (benign): `m (n + 1) / m n` at `m 0 = 0`, under `∀ᶠ n in atTop`.
- `problem_10_7` (benign): `ε / α` at `α = 0`; it only serves `M < 0`, and every `M ≥ 0` asks for
  `α > M ≥ 0` anyway.
- `problem_10_8.variants.quadratic` (self-refuting): `minpoly ℚ ξ = 0` for transcendental `ξ`,
  whose `natDegree 0` falsifies `natDegree = 2`.

## Notes on the checks

- `Problem10_6.IsGenuinelySublacunary` is certified: `c / log n` at `n = 0, 1` (and `log` at `0`)
  under `∀ᶠ n in atTop` is harmless because `Filter.Eventually` is tagged with
  `∀ᶠ x in f, DefinedAt p x` (below). Without that tag the definition would fail itself, being
  independent of the arguments at those values.
- `grind` misses `↑n = 0 → 0 ≤ -c` from `2 ≤ n` (a cast); `norm_cast at h; omega` proves it.
- The `limsup`/`liminf` tags (`IsBoundedUnder`, `IsCoboundedUnder`) are often provable from
  bounds of the sequence (`Int.fract`, nonnegative terms): `Filter.isBoundedUnder_of`,
  `Filter.isCoboundedUnder_le_of_le`, `Filter.IsCobounded.of_frequently_le`. A named tactic for the
  first two would help.

## Tagging `Filter.Eventually`

`Filter.Eventually p f` is tagged `if [∀ᶠ x in f, DefinedAt p x]`, so the obligations of a
`∀ᶠ x in atTop, P x` concern large `x` only. The checks use `wd_eventually` and, before hand
proofs written for the pointwise obligations, `wd_pointwise`.
