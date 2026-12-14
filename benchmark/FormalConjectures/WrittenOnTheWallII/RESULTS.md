# Written on the Wall II: results

The 48 files of `benchmark/FormalConjectures/WrittenOnTheWallII/` (source, setup and markers:
`benchmark/README.md`; formal-conjectures commit `12eb5ac3`; upstream's `Test` has only test
statements and is left out): 48 statement checks (the declarations tagged `category research …`,
one per file), and the 15 local definitions checked against their explicit conditions where they
are declared, 63 checks. The graph invariants come from the vendored `FormalConjecturesForMathlib`
(`Combinatorics/SimpleGraph/*`), tagged in its mirror. `status.tsv` is the last run
(`python3 scripts/benchmark.py run wotw`), `triage.tsv` lists every unsolved obligation.

**38 of the 48 statements are certified (none with a `sorry`), 10 fail, all 15 definitions are
certified; every failure is triaged.** No statement is false, vacuous or weaker than intended
because of junk. All 10 failures are benign: the junk value is the documented one, coincides with
the intended value, or only enters in a case where the inequality holds anyway.

## Summary

| Outcome | Statements | Definitions |
|---|---|---|
| certified by `wd_discharger` alone (definitions: or the generated `wd_conds`) | 2 | 12 |
| certified with a hand proof (one uniform `all_goals first \| …` block per file) | 36 | 3 |
| certified with a `sorry` | 0 | 0 |
| **certified** | **38** | **15** |
| `junk, benign`: junk only at degenerate values or coinciding with the intended value | 10 | 0 |
| **failing** | **10** | **0** |

Definitions with `if []` and a proof in their `by` block: `alphaCore` (101), `localIndependenceMin`
(145), `havelHakimiZeroStep` (291: each Havel–Hakimi step shortens the list,
`havelHakimiStep_iterate_length`, so the `sInf` is over a nonempty set, as its docstring argues).
In `conjecture146` and `conjecture314` the obligations `Nonempty α ∧ radius ≠ ⊤` and
`Nonempty ∧ BddAbove` of the `sSup` arrive as separate goals, and the proofs are split.

## The recurring side conditions

Almost every file needs the same few facts about a finite, connected, nontrivial graph, which
`grind` does not find. Each file closes them with the alternatives it needs out of:

| Obligation (from the tag of) | Proof | Files |
|---|---|---|
| `BddAbove {n \| ∃ s, G.IsNIndepSet n s}` (`indepNum`) | `⟨Fintype.card _, by rintro _ ⟨s, hs⟩; exact hs.card_eq ▸ s.card_le_univ⟩` | 9 |
| `BddAbove {n \| ∃ s, P s ∧ #s = n}` (`b`, `largestInducedForestSize`) | `⟨Fintype.card _, by rintro _ ⟨s, -, rfl⟩; exact s.card_le_univ⟩` | 14 |
| `Nonempty α`, `Finite α` (`averageIndepNeighbors`, `radius.toNat`, …) | `infer_instance` (from `[Nontrivial α]`), or `‹G.Connected›.nonempty` | 15 |
| `(G.neighborSet v).Finite` (`indepNeighborsCard`) | `intros; exact Set.toFinite _` | 7 |
| `G.ediam ≠ ⊤`, `G.radius ≠ ⊤`, `G.eccent v ≠ ⊤` | `connected_iff_ediam_ne_top`, `radius_ne_top_iff`, `eccent_le_ediam` | 11 |
| `G.Preconnected`, `G.Reachable u v` (`dist`, `distMaxSet`) | `‹G.Connected›.preconnected` | 8 |

Single ones: `0 < averageEccentricity G` (103, every eccentricity is finite and nonzero),
`⌊deg_avg⌋ ≠ 0` (20) and `l_avg G ≠ 0` (58) (every vertex has a neighbour), a vertex of maximum
degree / maximum eccentricity / in the centre (33, 142–146, 5), an independent dominating set
(3, 327: an independent set of maximum size dominates), a total dominating set (291: `univ`), an
induced path (314: a single vertex), `(graphSquare G).radius ≠ ⊤` (146: `G ≤ graphSquare G`),
`dp G` (36).

## Typical failures

- **`girth` of an acyclic graph** (141, 142, 143, 144): `G.girth` needs `¬ G.IsAcyclic`; for trees
  it is `0`, which the docstrings state ("0 if acyclic") and the solved proofs use.
- **Intended floor** (101): `(n + #alphaCore G) / 2` in `ℕ`, the docstring's
  `⌊(n + |alphaCore(G)|) / 2⌋`.
- **Documented `0` for sets with fewer than two vertices** (23 `distAvgSet`, 65 `distMin`, 32
  `distavgA`): with a unique maximum-/minimum-degree vertex the value is `0`, as documented; in the
  refuted conjectures 23 and 65 this only lowers the conjectured bound, so it cannot create a
  spurious counterexample.
- **Local functions checked at every argument** (32 `eccavg S`, 34 `distAvg S`): `let`-bound
  averages divide by `#S` (or a pair count) for every `S`, but are applied only to nonempty sets.
- **No non-edge** (4): `NG ⊤` is the undocumented fallback `n`; the bound then reads
  `n - 1 ≤ Ls(K_n)`, which holds (a star is a spanning tree with `n - 1` leaves).

## Findings about the checker and the tags

1. **`grind` closes no instance goals**: `Nonempty α` under `[Nontrivial α]` and `Finite α`
   under `[Fintype α]` are left open in 15 of the certified files (and `Finite ↥H` in Kourovka
   20.76). `infer_instance` in the discharger (or in a named tactic) would close them.
2. **Finite graphs and `sSup`/`indepNum` tags**: the tags of `indepNum`,
   `largestInducedBipartiteSubgraphSize`, `largestInducedForestSize` and `indepNeighborsCard`
   ask for boundedness/finiteness that always holds under `[Fintype α]`; 19 files repeat the same
   two one-line proofs. A named tactic (`wd_graph`, the table above) would certify most of this
   collection without per-file blocks.
3. **`exact_mod_cast` inside `first | … | …` does not fail over**: it logs its error and
   continues (error recovery), so later alternatives are never tried and the check fails with "the
   proof contains metavariables" (19). `exact Nat.cast_ne_zero.2 …` works.
4. **A condition `if []` is not available when the definition is more general than its uses**:
   `indepNumDeleteVertex` (101) and `largestInducedPathSize` (314) do not take `[Fintype α]`
   (unused section variables are dropped), so their conditions quantify over all types, where the
   boundedness fails; the proofs are in the statements' checks.
5. **Local `let` functions** are checked at every argument rather than at their uses (32, 34), as
   function arguments are elsewhere (Wikipedia: Brennan, `IsPolyTime`).
