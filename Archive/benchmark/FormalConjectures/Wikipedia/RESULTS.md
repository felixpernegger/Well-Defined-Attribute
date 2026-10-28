# Wikipedia problems (formal-conjectures): results

The 158 files of `FormalConjectures/Wikipedia` (formal-conjectures commit `12eb5ac3`), one
benchmark file each, checked with `prove_well_defined` against the tags of `WellDefinedOldMathlib`.
The main statements are the declarations tagged `category research …` or `textbook`, 505 of them,
plus 3 recursive local definitions certified on their own: 508 checks. `wd_discharger` is plain
(`wd_unfold`, `grind`); what it misses is proved per statement in `prove_well_defined X by …`. See
`Archive/benchmark/README.md` for the setup; `status.tsv` is the last run, `triage.tsv` lists every
unsolved obligation.

**443 of the 508 checks succeed** (63 of them with a `sorry` for an evidently true side
condition), **65 fail**, and **every failure is triaged** (a comment above its check).

**No statement is false or vacuous because of junk.** One statement is weaker than intended:

| Problem | What | |
|---|---|---|
| `EllipticCurveRank.avg_rank_lt_0885` | `limsup (average rank over heightLE H) < 0.885`: that the average rank is bounded is part of the claim, and in `ℝ` the `limsup` of an unbounded sequence is `0 < 0.885`, so the statement would also hold if the average ranks were unbounded. They are bounded (Bhargava–Shankar), so it is true either way. | weaker than intended |

## Summary

| Outcome | Statements |
|---|---|
| certified by `wd_discharger` alone | 294 |
| certified with the named tactics of `Archive/WellDefinedOldBenchmark.lean` (`wd_leaves`, `wd_arith`, `wd_lt_tactics`, `wd_erdos`) | 59 |
| certified with a hand proof | 27 |
| certified with a `sorry` (evidently true side condition, reason in the file) | 63 |
| **certified in total** | **443** |
| `junk, benign`: junk only at degenerate values, in limits, or coinciding with the intended value | 51 |
| `junk, self-refuting`: the junk value falsifies the hypothesis containing it | 11 |
| `junk, benign (excluding)`: the junk value excludes a degenerate case the problem excludes too | 2 |
| `JUNK, weaker than intended` (table above) | 1 |
| **failing in total** | **65** |

**Correction (2026-10-26, found while porting to the new design):** the three Sendov statements
were "certified with a `sorry`", but the sorry also closed a false conjunct: the generated
`IsSendov.WellDefinedAt f` contains `f ≠ 0` (from `natDegree`), so the obligation included
`∀ f, f ≠ 0`. They now fail as `junk, self-refuting`: `natDegree 0 = 0` falsifies
`2 ≤ f.natDegree` in `IsSendov`, which excludes `f = 0` as intended.

## Typical failures

- **Asymptotic contexts** (`atTop`, `Tendsto`, `=O`, `~[atTop]`, `∀ᶠ`, `liminf`): `log n`, `1 / n`,
  `x ^ e` at small or negative arguments, ratios `0 / 0` for small `H` (elliptic curves of bounded
  height, quadratic twists), `π(N) = 0` for `N ≤ 2` (Sato–Tate). A limit cannot see them.
- **Function arguments must be defined everywhere**: `Nat.primeFactorsList` at `0` (`IsPolyTime`),
  the integral means spectrum for `r ≥ 1` (Brennan), although only `r → 1⁻` matters.
- **Self-refuting**: `x ^ a - y ^ b = 1` (Catalan) and `a x ^ n - b y ^ m = c > 0` (Pillai)
  truncate to `0`; `mahlerMeasure 0 = 0` falsifies `mahlerMeasureZ f > 1` (Lehmer);
  `natDegree 0 = 0` falsifies `2 ≤ p.natDegree` (mean value problem).
- **Benign junk with the intended value**: `p - 3` gives `Icc 2 0 = ∅` for `p = 2, 3` (regular
  primes); `orderOf (a : ZMod p) = 0` keeps `p ∣ a` out of Artin's `S a`; `4 ^ 0 - 3 = 0` is
  already `2 ^ 0 - 1` (new Mersenne conjecture); `Nat.log2 0` gives the factor `1` of an empty
  product (Kisielewicz); `cycleGraph 2` is a single edge (Sidorenko); `homDensity` into an empty
  graph is `0`.
- **Bad primes**: `ratRed` inverts denominators mod `p`, junk at the finitely many primes dividing
  one; the level `N` in the modularity theorem may include them, and a density ignores them.

## Sorries

66 certified statements use `-- sorry:` for side conditions that are evidently true but not short:
Mordell–Weil for the ranks of elliptic curves (`mordell_weil`, itself sorried upstream, and four
explicit curves without an `IsElliptic` instance), Bloch's and Landau's constants (`sSup` of a set
bounded by `1`), finitely many Turing machines with `n` states (`BB n`), lattice points in a ball
(Gauss circle), integer points of positive definite forms (Tunnell), finiteness of Cayley balls
(gap conjecture) and of linear extensions (1/3–2/3 conjecture), diameters of Cayley graphs of
finite groups, integrability on bounded domains (Pompeiu) and of Gerver's piecewise polynomial
`r`, analyticity of `p`-valent functions (Goodman), pebbling numbers
of connected graphs, iterates of `σ` (superperfect numbers), Dirichlet's approximation theorem
(Littlewood), convergence of the `Δ` product (`multipliable`, sorried upstream). Each has its
reason next to it.

## Findings about the checker and the tags

1. **Context pruning drops instance binders**, as in LeanTriathlon and Erdős: all files set
   `well_defined.pruneContext false`.
2. **Asymptotic contexts** are again the main source of benign failures (30 of the 62), and
   function arguments that only matter near a point (Brennan) or at large arguments (`IsPolyTime`).
3. **`Prime` vs `Nat.Prime`**: `Nat.nth Prime n` with `_root_.Prime` needs the infinitude of
   `Set.ofPred Prime`, which only follows from `Nat.infinite_setOfPred_prime` via `Nat.prime_iff`
   (`wd_leaves`).
4. **The generator** missed two statements: an `example` (named by hand, `DiophantineTuple`) and a
   comment between attribute and theorem (`ArtinPrimitiveRootsConjecture`); the checks were added
   by hand. A statement continued at column 0 (`EulerBrick`) needed its check moved.
5. **Names with `'`** (`exists'`, Erdős `isSidon'`) were truncated by the failure regexes of the
   scripts; fixed in `benchmark.py`.
