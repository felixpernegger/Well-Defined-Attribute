# Benchmarks for the new design

The benchmarks of `Archive/benchmark/` (miniF2F, LeanTriathlon, and the collections of
formal-conjectures), ported to the attribute of the new design (`WellDefined`). Each file
`benchmark/<path>.lean` is the port of `Archive/benchmark/<path>.lean`: the same statements, the
same triage comments, sorries and `-- ported:` edits, with the old commands replaced.
`PORTING.md` is the procedure (and agent brief) for re-proving and re-triaging a ported file.
Sources, markers and the meaning of the triage buckets are as in `Archive/benchmark/README.md`; each
collection's `RESULTS.md` here states its counts and every verdict that differs from the old one.

## Setup

- Every file is a module, like upstream (`module`, `public import …`,
  `@[expose] public section`; see "Modules" in the root `CLAUDE.md`).
- `public import WellDefinedBenchmark` (`WellDefinedBenchmark.lean`): Mathlib, `WellDefined`,
  the tags of `WellDefinedMathlib`, and the named tactics of `Archive/WellDefinedOldBenchmark.lean`
  (without `wd_unfold`), plus `wd_conds`. miniF2F imports `WellDefined` and
  `WellDefinedMathlib` directly and keeps its local `wd_discharger` extensions, as in old.
- `WellDefinedMathlib` (`WellDefinedMathlib/`) started as a copy of the mirror
  `Archive/WellDefinedOldMathlib/` importing `WellDefined`, and is now where tags are maintained
  (the old mirror is frozen); build it with `python3 scripts/mirror.py build`. The `for body`
  tags of `LiveLeanTriathlonSorry` are explicit conditions here (`-- port:`).
- `wd_discharger` is plain `grind`; what it misses is proved explicitly.

## How the old commands were ported

`python3 scripts/benchmark.py dump SUITE` runs each old file with
`Archive/scripts/DumpConditions.lean` appended and records, for every `@[well_defined for body]`
definition, its conditions as the old design resolves them (simplified by `well_defined_iff`;
closed conditions dropped). `benchmark.py port SUITE` then writes the new file:

| old | new |
|---|---|
| `@[well_defined for body] def f …` | `@[well_defined if [conds] by all_goals try wd_conds] def f …` with the dumped conditions; `@[well_defined]` if `f` had no obligations. A condition `bar.WellDefinedAt as` becomes `well_defined% (bar as)`, i.e. the explicit conditions of `bar`. Inaccessible explicit arguments are named `xᵢ` (`@[well_defined _ x1 if …]`). |
| `well_defined_iff …` | commented out below the definition (`-- port:`): its simplified conditions are the definition's conditions now, and its proof may be needed to prove them |
| `prove_well_defined X` | `attribute [well_defined] X` |
| `prove_well_defined X by tac` | `attribute [well_defined by tac] X`, without `wd_unfold` |
| `@[well_defined if …] def f` + `prove_well_defined f by tac` | `attribute [well_defined if … by tac] f` (recursive definitions) |

`port` refuses to overwrite existing files (they are maintained by hand afterwards); `--force`
regenerates.

## Differences from the old design

- **Definitions are checked where they are defined.** A definition's conditions must cover its
  body (each condition may assume the earlier ones, and must itself be well defined). If the
  check fails the definition is a failing check of its own, and its conditions are still used at
  its uses.
- **Junk in a constant or in a condition independent of the arguments** (e.g. `gamma :=
  limsup (… / n ^ 2)`) is reported once, at the definition; the old design attached it to every
  statement using the definition. Such statements may pass here while they failed in old.
- **Conditions are explicit**: no `foo.WellDefinedAt`, no `well_defined_iff`, no `wd_unfold`.

## Markers

As in `Archive/benchmark/README.md`, plus `-- port:` for edits caused by the design change. A
failing definition is triaged by a comment directly above its `@[well_defined …]` attribute (or
its docstring), with the usual bucket prefix; a failing statement above its
`#well_defined_obligations`.

## Running

`python3 scripts/benchmark.py run SUITE [-j 3] [NAME…]` (logs in `.lake/new-<suite>/`,
`status.tsv` next to the files), `buckets SUITE` (`triage.tsv`), `triaged SUITE [--list]` (every
failing check and its bucket; lists the untriaged ones). These act on `benchmark/`; `--old`
runs the frozen old files instead.
