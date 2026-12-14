# Wikipedia problems: results

The 158 files of `benchmark/FormalConjectures/Wikipedia/` (source, setup and markers:
`benchmark/README.md`): 508 checks (505 statements and 3 recursive definitions), and every local
definition checked against its explicit conditions where it is declared. `status.tsv` is the last
run (`python3 scripts/benchmark.py run wikipedia`), `triage.tsv` lists every unsolved obligation.

**448 of the 508 checks are certified, 60 fail; 7 definitions fail their own check; every
failure is triaged.** No statement is false or vacuous because of junk. One statement is weaker
than intended:

| Problem | What | |
|---|---|---|
| `EllipticCurveRank.avg_rank_lt_0885` | `limsup (average rank over heightLE H) < 0.885`: that the average rank is bounded is part of the claim, and in `ℝ` the `limsup` of an unbounded sequence is `0 < 0.885`, so the statement would also hold if the average ranks were unbounded. They are bounded (Bhargava–Shankar), so it is true either way. | weaker than intended |

## Failing definitions and moved junk

Junk in a constant, in an argument-independent condition, or in a function argument under a binder
(`Set.image`, integration variables) is reported once, at the definition. The statements using the
definition then pass.

| Check | Verdict | Why |
|---|---|---|
| `Sendov.IsSendov` (definition) | `junk, benign` | `natDegree 0 = 0` falsifies `2 ≤ f.natDegree`, excluding `f = 0` as intended. `sendov_conjecture` and its 2 variants are certified: the rest is proved (`natDegree_two_le_wd`, the derivative has a root). |
| `DedekindNumber.kisielewiczFormula` (definition) | `junk, benign` | `Nat.log2 0` gives the factor `1` of an empty product; `DedekindNumber.M_eq_kisielewiczFormula` is certified. |
| `Bloch.blochRadius`, `Bloch.landauRadius` (definitions) | `junk, benign` | `ENNReal.ofReal '' {r | …}` needs `0 ≤ r`; every `r ≤ 0` is in the set and maps to `0`, so the supremum is unchanged. The checker checks a function argument on the set; these are used only in API lemmas. |
| `Brennanconjecture.integralMeansSpectrum` (definition) | `junk, benign` | `0 < 1 - r`, `log (1 - r) ≠ 0` for every `r`, independent of the arguments; the two Brennan statements still fail. |
| `SatoTateConjecture.satoTateIntegral` (definition) | `junk, benign` | `0 ≤ 1 - x²` for the integration variable: the density extended by `0`, as intended (used only in a test statement). |
| `ErdosRadoSunflowerConjecture.f` (definition, inlined Erdős 20) | `junk, benign` | `ncard` of infinite sets is `0`; `erdos_20` passes. |

The proofs sit at the definitions where the obligations arise: Bloch's 8 statements are certified
without `sorry` (the obligations are proved at `blochConstant`, `univalentBlochConstant`,
`landauConstant`); MovingSofa has one sorry at `gerversSofa` (integrability of Gerver's piecewise
polynomial `r`); RamanujanTau's `Δ` uses the upstream-sorried `multipliable` directly; MoserWorm,
FermatCatalan, Mills, Pollock and SparseRuler prove their obligations in definitions.

## Summary

| Outcome | Checks |
|---|---|
| certified | 448 |
| `junk, benign` | 49 |
| `junk, self-refuting` | 8 |
| `junk, benign (excluding)` | 2 |
| `JUNK, weaker than intended` (`EllipticCurveRank`) | 1 |
| **failing** | **60** |
| failing definitions (above), all `junk, benign` | 7 |

`junk, benign (excluding)`: the junk value excludes a degenerate case the problem excludes too.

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

Certified statements use `-- sorry:` for side conditions that are evidently true but not short:
Mordell–Weil for the ranks of elliptic curves (`mordell_weil`, itself sorried upstream, and four
explicit curves without an `IsElliptic` instance), Bloch's and Landau's constants (`sSup` of a set
bounded by `1`), finitely many Turing machines with `n` states (`BB n`), lattice points in a ball
(Gauss circle), integer points of positive definite forms (Tunnell), finiteness of Cayley balls
(gap conjecture) and of linear extensions (1/3–2/3 conjecture), diameters of Cayley graphs of
finite groups, integrability on bounded domains (Pompeiu) and of Gerver's piecewise polynomial
`r`, analyticity of `p`-valent functions (Goodman), pebbling numbers of connected graphs, iterates
of `σ` (superperfect numbers), Dirichlet's approximation theorem (Littlewood), convergence of the
`Δ` product (`multipliable`, sorried upstream). Each has its reason next to it.

## Findings

1. **Junk in constants, in argument-independent conditions, and in function arguments under a
   binder** (`Set.image`, integration variables) is reported at the definition.
2. **Conditions nested through `well_defined%` grow quickly**: generated conditions that cascade
   into the next definition's conditions caused heartbeat timeouts (MovingSofa, DedekindNumber,
   Juggler); dropping trivial or duplicate conditions fixed them.
3. **A condition false for every argument makes a definition unusable** (`IsSendov`'s `f ≠ 0`,
   `kisielewiczFormula`): such conditions are left out, so the junk is reported at the
   definition.
4. **Asymptotic contexts** are the main source of benign failures, and function arguments that
   only matter near a point (Brennan) or at large arguments (`IsPolyTime`).
5. **`Prime` vs `Nat.Prime`**: `Nat.nth Prime n` with `_root_.Prime` needs the infinitude of
   `Set.ofPred Prime`, which only follows from `Nat.infinite_setOfPred_prime` via `Nat.prime_iff`
   (`wd_leaves`).
6. `grind` closes no instance obligations (`CompleteSpace ℝ`, `Module.Free ℝ ℝ²`); `wd_conds`
   misses instances of `∀`-conditions with an unused bound variable.

## Tagging `Filter.Eventually` (2026-10-28)

`Filter.Eventually p f` is tagged `if [∀ᶠ x in f, DefinedAt p x]`, so the obligations of a
`∀ᶠ x in atTop, P x` concern large `x` only. The checks use `wd_eventually` and, before hand
proofs written for the pointwise obligations, `wd_pointwise`. Certified by this:
`oppermann_conjecture.ferreira_large_x` (`junk, benign` before: `x - 1` at `x = 0`).
