# OEIS in the new design: results

The 225 files of `Archive/benchmark/FormalConjectures/OEIS/`, ported to the new design
(`benchmark/README.md`): the 385 checks of old (332 statements and 53 recursive definitions),
and every local definition checked against its explicit conditions where it is declared.
`status.tsv` is the last run, `triage.tsv` lists every unsolved obligation.

**312 of the 385 checks are certified, 73 fail; 4 definitions fail their own check; every
failure is triaged.** Old: 302 certified, 83 failing. The old verdicts of the table in the old
`RESULTS.md` are unchanged: `OeisA153330.conjecture4` is false because of junk (`JUNK, stronger
than intended`), and `OeisA112521.conjecture`, `OeisA340737.a`, `.b` and `OeisA289411.a_symm` are
UNRESOLVED.

## Differences from the old design

| Check | old → new | Why |
|---|---|---|
| `OeisA110854.conjecture` | fail → certified | The local `p k = prime (k - 1)` asks `1 ≤ k` at every `k`, although `a n` only uses it at `k ≥ 1`; this junk is now reported at `a`. |
| `OeisA110854.a` (definition) | – → `junk, benign` | the same junk, at the definition |
| `OeisA317940.f_nonnegative` | fail → certified | `a005187 e` sums `e / 2 ^ k` (intended floor); the condition `∀ e, well_defined% (a005187 e)` does not depend on the argument and is false, so it was dropped and the junk is reported at `a046644`. |
| `OeisA317940.a046644` (definition) | – → `junk, benign` | the same junk, at the definition |
| `OeisA325046.odd_a_implies_pronic` | fail → certified | `a N` binds `R := N - n (k + 1)` before its guard; the obligation `n (k + 1) ≤ N` for every `k ≤ n ≤ N` is false for every `N ≥ 1`, so it is not a condition of `a`, and the junk is reported at `a`. |
| `OeisA325046.a` (definition) | – → `junk, benign` | the same junk, at the definition |
| `OeisA87455.conjecture` | fail → certified | The frequencies in `SatisfiesBenford` divide by `N` (junk only at `N = 0`, ignored by `Tendsto … atTop`); reported at the definition. |
| `OeisA87455.SatisfiesBenford` (definition) | – → certified | the same junk, at the definition; certified since `Tendsto` is tagged (below) |
| `OeisA300997.a` (definition) | – → `junk, benign` | `half_floor m = m / 2` and `half_ceil m = (m + 1) / 2` are intended truncations; their `let`s come before the `if`. Old never checked `a` on its own; `a_succ_eq` still fails for the same reason, as in old. |

No other verdict changed. The sorries are the old ones (same reasons); some moved from
statement checks into the definitions whose conditions they prove.

## Summary

| Outcome | Checks |
|---|---|
| certified | 312 |
| `junk, benign` | 60 |
| `junk, self-refuting` | 7 |
| `junk, benign (excluding)` | 1 |
| `JUNK, stronger than intended` (`OeisA153330.conjecture4`) | 1 |
| `UNRESOLVED` (as in old) | 4 |
| **failing** | **73** |
| failing definitions (above), all `junk, benign` | 4 |

## Findings about the port and the new design

1. **Junk in conditions independent of the arguments, and junk of local functions used only at
   guarded arguments, is reported at the definition** (110854, 317940, 87455), so the statements
   using them pass.
2. **A `let` before a guard gave a condition false for almost every argument** (325046, 300997):
   the `let` value's obligations were required at the `let`, as in old, so such a definition could
   only fail its own check. Its dumped conditions were thousands of lines long (each use of the
   `let` repeats them) and timed out; they were replaced by `@[well_defined]`. Since 2026-11-09 a
   `let` value is checked at its uses, under their guards, and both definitions pass.
3. Generated conditions that hold for every argument (110854) are dropped, as in Wikipedia; a
   definition's `by` block often needs `done` after each alternative of `first`, since an
   alternative that makes progress without closing the goal stops `first` (287616).

## Tagging `Filter.Tendsto` (2026-10-27)

With `Filter.Tendsto` tagged `if [∀ᶠ x in l₁, DefinedAt f x]` and the checks using
`wd_eventually`, the divisions by `n` at `n = 0` inside `Tendsto … atTop` are no longer
obligations: `OeisA105751.conjecture`, `.variants.moll_p_mod_4_eq_1`, `OeisA120424.conjecture1`,
`OeisA51293.tendsto_aReal_asymptotic` (all `junk, benign` before) and the definition
`OeisA87455.SatisfiesBenford` are certified.

## Tagging `Filter.Eventually` (2026-10-28)

`Filter.Eventually p f` is tagged `if [∀ᶠ x in f, DefinedAt p x]`, so the obligations of a
`∀ᶠ x in atTop, P x` concern large `x` only. The checks use `wd_eventually` and, before hand
proofs written for the pointwise obligations, `wd_pointwise`. Certified by this:
`OeisA111291.conjecture` (`junk, benign` before: `log x` and `x / (2 log x)` for small `x`).

## Tagging the asymptotic notations and `limsup` (2026-10-28)

`Asymptotics.IsBigO`, `IsLittleO`, `IsTheta`, `IsBigOWith` and `IsEquivalent` (`=O[`, `=o[`,
`=Θ[`, `~[`, and the `≪`/`≫` of formal-conjectures) are tagged with `∀ᶠ x in l, DefinedAt f x` for
both functions, `Filter.IsBoundedUnder`/`IsCoboundedUnder` likewise, and `limsup`/`liminf` (and
`blimsup`/`bliminf`) get the condition `∀ᶠ x in f, DefinedAt u x` before their boundedness
conditions. The checks use `wd_eventually` (and `wd_pointwise` before hand proofs). Certified by this:
`OeisA34693.a_isBigO` (`junk, benign` before: `log` and `a 0` at `n = 0, 1`).
