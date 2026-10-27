# Wikipedia problems in the new design: results

The 158 files of `old/benchmark/FormalConjectures/Wikipedia/`, ported to the new design
(`new/benchmark/README.md`): the 508 checks of old (505 statements and 3 recursive definitions),
and every local definition checked against its explicit conditions where it is declared.
`status.tsv` is the last run, `triage.tsv` lists every unsolved obligation.

**448 of the 508 checks are certified, 60 fail; 7 definitions fail their own check; every
failure is triaged.** Old (after the Sendov correction of 2026-10-26): 443 certified, 65 failing.
As in old, one statement is weaker than intended (`EllipticCurveRank.avg_rank_lt_0885`, see the
old `RESULTS.md`); no statement is false or vacuous because of junk.

## Differences from the old design

| Check | old → new | Why |
|---|---|---|
| `Sendov`: `sendov_conjecture` and its 2 variants | fail (self-refuting) → certified | The junk `natDegree 0 = 0` is now reported at `IsSendov` (it falsifies `2 ≤ f.natDegree`, excluding `f = 0`); the rest is proved (`natDegree_two_le_wd`, the derivative has a root). |
| `Sendov.IsSendov` (definition) | – → `junk, benign` | the same junk, at the definition |
| `DedekindNumber.M_eq_kisielewiczFormula` | fail → certified | The junk (`Nat.log2 0`) is reported at `kisielewiczFormula`. |
| `DedekindNumber.kisielewiczFormula` (definition) | – → `junk, benign` | same reason as old's verdict of the statement |
| `Bloch.blochRadius`, `Bloch.landauRadius` (definitions) | – → `junk, benign` | `ENNReal.ofReal '' {r | …}` needs `0 ≤ r`; every `r ≤ 0` is in the set and maps to `0`, so the supremum is unchanged. New checks a function argument on the set; old never checked these (used only in API lemmas). |
| `Brennanconjecture.integralMeansSpectrum` (definition) | – → `junk, benign` | `0 < 1 - r`, `log (1 - r) ≠ 0` for every `r`, independent of the arguments (old reported it at the two Brennan statements, which still fail). |
| `SatoTateConjecture.satoTateIntegral` (definition) | – → `junk, benign` | `0 ≤ 1 - x²` for the integration variable: the density extended by `0`, as intended (used only in a test statement in old). |
| `ErdosRadoSunflowerConjecture.f` (definition, inlined Erdős 20) | – → `junk, benign` | `ncard` of infinite sets is `0`; old's verdict of `erdos_20`, whose definitions old did not check in this file. |

No other verdict changed. Where proofs moved from statements into definitions, the statements now
pass with fewer or no sorries: Bloch's 8 statements are certified without `sorry` (the obligations
are proved at `blochConstant`, `univalentBlochConstant`, `landauConstant`); MovingSofa's 4
statement sorries became one sorry at `gerversSofa` (old's reason, integrability of Gerver's
piecewise polynomial `r`); RamanujanTau's `Δ` uses the upstream-sorried `multipliable` directly.
MoserWorm, FermatCatalan, Mills, Pollock and SparseRuler moved their proofs into definitions.

## Summary

| Outcome | Checks |
|---|---|
| certified | 447 |
| `junk, benign` | 50 |
| `junk, self-refuting` | 8 |
| `junk, benign (excluding)` | 2 |
| `JUNK, weaker than intended` (`EllipticCurveRank`) | 1 |
| **failing** | **61** |
| failing definitions (above), all `junk, benign` | 7 |

## Findings about the port and the new design

1. **Junk in constants, in argument-independent conditions, and in function arguments under a
   binder** (`Set.image`, integration variables) is reported at the definition.
2. **Conditions nested through `well_defined%` grow quickly**: generated conditions that cascade
   into the next definition's conditions caused heartbeat timeouts (MovingSofa, DedekindNumber,
   Juggler); dropping trivial or duplicate generated conditions fixed them.
3. **A condition false for every argument makes a definition unusable** (`IsSendov`'s `f ≠ 0`,
   `kisielewiczFormula`): such conditions were dropped, so the junk is reported at the definition.
4. **Old soundness slip found by the port**: old's Sendov sorries also closed the false conjunct
   `∀ f, f ≠ 0` (corrected in old's `RESULTS.md`).
5. `grind` closes no instance obligations (`CompleteSpace ℝ`, `Module.Free ℝ ℝ²`); `wd_conds`
   misses instances of `∀`-conditions with an unused bound variable.

## Tagging `Filter.Eventually` (2026-10-28)

`Filter.Eventually p f` is tagged `if [∀ᶠ x in f, DefinedAt p x]`, so the obligations of a
`∀ᶠ x in atTop, P x` concern large `x` only. The checks use `wd_eventually` and, before hand
proofs written for the pointwise obligations, `wd_pointwise`. Certified by this:
`oppermann_conjecture.ferreira_large_x` (`junk, benign` before: `x - 1` at `x = 0`).
