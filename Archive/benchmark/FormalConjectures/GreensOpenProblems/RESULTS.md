# Ben Green's open problems (formal-conjectures): results

The 57 files of `FormalConjectures/GreensOpenProblems` (formal-conjectures commit `12eb5ac3`),
one benchmark file each, checked with `prove_well_defined` against the tags of `WellDefinedOldMathlib`.
Problems 63 and 81 only point to Erdős 424 and 510 (`ErdosProblems/`) and are left out, so 55 files.
The main statements are the declarations tagged `category research …` or `textbook`: 218 checks.
`wd_discharger` is plain (`wd_unfold`, `grind`); what it misses is proved per statement in
`prove_well_defined X by …`, or once per local definition in a `well_defined_iff … if [] := …`
below it. See `Archive/benchmark/README.md` for the setup; `status.tsv` is the last run, `triage.tsv`
lists every unsolved obligation.

**156 of the 218 checks succeed** (57 of them through one of 13 `sorry`s for an evidently true
side condition), **62 fail**, and **every failure is triaged** (a comment above its check).

**No statement is false, vacuous or weaker than intended because of junk.** All 62 failures are
benign; 43 of them are asymptotic statements.

## Summary

| Outcome | Checks |
|---|---|
| certified by `wd_discharger` alone | 34 |
| certified with the named tactics of `Archive/WellDefinedOldBenchmark.lean` (`wd_arith`, `wd_lt_tactics`, `wd_erdos`, `wd_split`) | 15 |
| certified with a hand proof, in `prove_well_defined … by` (`positivity`, short proofs) or in a `well_defined_iff` of a local definition | 50 |
| certified with a `sorry` (evidently true side condition, reason in the file) | 57 |
| **certified in total** | **156** |
| `junk, benign`: junk only at degenerate values, in limits, or coinciding with the intended value | 61 |
| `junk, benign (excluding)`: the junk value excludes a degenerate case the problem excludes too | 1 |
| **failing in total** | **62** |

Local definitions with a hand-proved `well_defined_iff … if []` (always defined) or with a
simpler condition: `W` (14, through the van der Waerden sorry), `f`, `g` (16), `C` (19), `N₀`
(22), `max013AffineTranslates` (24), `HasLargeGapDilate`, `HasCosetHole` (32), `m` (37),
`LargestAdmissibleCardinality`, `C₂` (38), `proportionCoverable` (39), `minDensity`,
`minDensityFinset` (40), `CohnElkiesAdmissible`, `CohnElkiesOptimal` (42), `maxY` (46, sorry),
`guaranteedMaxCosetDim` (51, `if α ≤ 1`), `AllowedSetSize` (72, `if 1 ≤ k`). One such lemma
certifies every statement using the definition: 40 checks of 14 go through `W`'s.

## Typical failures

- **Asymptotic contexts** (`atTop`, `=O`, `=o`, `≪`, `~[atTop]`, `∀ᶠ`, `∃ᶠ`, `limsup`): 43 of
  the 62. `log N` and `log (log N)` at small `N` (2, 9, 14, 16, 25, 26, 32, 46, 51, 82), `N / log N`
  (25, 14), `x ^ e` with a possibly negative exponent at `0` (2, 14, 16, 36, 46, 77), `X ^ (1/4)`
  for `X < 0` (66), `k / √n` at `n = 0` (51), `gamma n` dividing by `n ^ 2 = 0` (24).
- **`sInf ∅ = 0` / `sSup ∅ = 0` where no witness exists**: `m p` at `p = 0, 1, 2` (27, under
  `primesAtTop`, which ignores finitely many primes), `guaranteedMaxCosetDim n α` for `α > 1` (51),
  `α n` for `n ≤ 2` (77), `minColours` at `k = 0` (21, the `excluding` case: the intended value is
  `∞`, and the problem tacitly has `k ≥ 1`), `AllowedSetSize 0 N` (72, the bound reads `0 ≤ 0`).
- **Intended truncation**: `p i / 2` and `(p + 1) / 2` in `ℕ` where the docstring asks for the
  floor (44, 47); `i + 1`, `i + 2` in `Fin 5`, "indices modulo 5" (12); `Ω (p - 2)` only at `p = 2`
  (64); the type `Icc 1 (2 r ^ 2 - 1)`, empty at `r = 0` as intended (14, 28 duplicate obligations).
- **Convolution under `eLpNorm`** (35, 8 checks): `c` needs `ConvolutionExistsAt f f a` at every
  `a` for every density `f` on `[0, 1]`, which fails (`f x ∝ |x - 1/2| ^ (-1/2)` diverges at
  `a = 1`). Benign: for integrable `f` it fails only on a null set, which `eLpNorm` ignores.
- **Function arguments must be defined everywhere** (77): `minTriangleArea S` for every `S`,
  although the image only uses non-collinear `S` (as Brennan and `IsPolyTime` in Wikipedia).
- **Degenerate parameters**: `(log (1 / α))⁻¹` at `α = 1` (85, excluded by `∀ᶠ α in 𝓝[>] 0`).

## Sorries

13 `-- sorry:` lemmas, which 57 checks rely on: the finite van der Waerden theorem for `W k r`
(14, 40 checks; Mathlib only has the infinite form, `Combinatorics.exists_mono_homothetic_copy`),
Rado's theorem (21), nonemptiness of the exponent set by [FSS20] (19) and of `N₀ r` by [GrSa25]
(22), the upstream-sorried `minCopies_set_nonempty` [Ma15] (41, four uses), boundedness of `maxY x`
by the Chinese remainder theorem (46), finiteness of the zero set of a nonzero trigonometric
polynomial (82), boundedness of the support functions of `Φ` and `Φ'`
(57). Each has its reason next to it.

## Findings about the checker and the tags

1. **Soundness gap (fixed): an argument whose type matches the parameter only up to unfolding
   dropped the obligation.** In 57, `supportFn (ZMod 3) ![-1, -3, 3] S` (`![…] : Fin 3 → ℂ` at a
   parameter of type `ZMod 3 → ℂ`) got no obligation at all: matching a pattern checked the types
   of assigned pattern variables at reducible transparency. They are now checked at default
   transparency, as the elaborator does (`PatternEntry.matchWith?`, regression in
   `Regressions.lean`). The obligations of 57 now appear and hold.
2. **Mathlib v4.35.0-rc2 cannot synthesize `Module (ZMod 2) (Fin n → ZMod 2)`** (plain
   `import Mathlib`), so 51–53 need `set_option backward.isDefEq.respectTransparency false`
   (`-- ported:`), and 50 uses it locally for `Module.rank_lt_aleph0`.
3. **Context pruning drops instance binders**, as before: all files set
   `well_defined.pruneContext false`.
4. **`grind` misses easy positivity** (`0 ≤ 2 ^ n`, `0 ≤ √x`, `√↑↑q ≠ 0`, `0 ≤ C * p ^ (1 - θ)`);
   `positivity` closed them (31, 32, 33, 39, 42).
5. **`sInf` on `ℕ` always asks for `BddBelow`**, closed by `OrderBot.bddBelow _`; noise only.
6. **The convolution tag** (`ConvolutionExistsAt` at every point) is stricter than uses under an
   integral or `eLpNorm` need (35).
7. A dependent type (`Σ r, Icc 1 (2 r ^ 2 - 1) → Fin 2`) gives one obligation per occurrence:
   28 near-identical obligations for one statement (14).
